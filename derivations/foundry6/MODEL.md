# foundry6 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Foundry.lean](Foundry.lean)

- [Calendar.lean](#src-calendar-lean)
- [Costs.lean](#src-costs-lean)
- [fattach.py](#src-fattach-py)
- [fau.py](#src-fau-py)
- [fbase.py](#src-fbase-py)
- [fbound.py](#src-fbound-py)
- [fcap.py](#src-fcap-py)
- [fcensus.py](#src-fcensus-py)
- [fcheck.py](#src-fcheck-py)
- [fcheckpt.py](#src-fcheckpt-py)
- [fclamp.py](#src-fclamp-py)
- [fclock.py](#src-fclock-py)
- [fcoal.py](#src-fcoal-py)
- [fcontrol.py](#src-fcontrol-py)
- [fcore.py](#src-fcore-py)
- [fcourse.py](#src-fcourse-py)
- [fcrown.py](#src-fcrown-py)
- [fcurve.py](#src-fcurve-py)
- [fdive.py](#src-fdive-py)
- [fdock.py](#src-fdock-py)
- [fdoors.py](#src-fdoors-py)
- [fdraw.py](#src-fdraw-py)
- [feast.py](#src-feast-py)
- [ffare.py](#src-ffare-py)
- [ffull.py](#src-ffull-py)
- [fhand.py](#src-fhand-py)
- [fharbor.py](#src-fharbor-py)
- [flattice.py](#src-flattice-py)
- [flight.py](#src-flight-py)
- [flintel.py](#src-flintel-py)
- [floft.py](#src-floft-py)
- [fmouth.py](#src-fmouth-py)
- [fnumber.py](#src-fnumber-py)
- [foffer.py](#src-foffer-py)
- [fopen.py](#src-fopen-py)
- [fpass.py](#src-fpass-py)
- [fpermit.py](#src-fpermit-py)
- [fpledge.py](#src-fpledge-py)
- [fplumb.py](#src-fplumb-py)
- [fports.py](#src-fports-py)
- [fprice.py](#src-fprice-py)
- [fprism.py](#src-fprism-py)
- [frate.py](#src-frate-py)
- [frazor.py](#src-frazor-py)
- [freplay.py](#src-freplay-py)
- [fretail.py](#src-fretail-py)
- [fring.py](#src-fring-py)
- [fsecond.py](#src-fsecond-py)
- [fshuttle.py](#src-fshuttle-py)
- [fslit.py](#src-fslit-py)
- [fspot.py](#src-fspot-py)
- [fstack.py](#src-fstack-py)
- [fstatic.py](#src-fstatic-py)
- [fstrata.py](#src-fstrata-py)
- [fsweep.py](#src-fsweep-py)
- [ftest.py](#src-ftest-py)
- [ftill.py](#src-ftill-py)
- [fvelocity.py](#src-fvelocity-py)
- [fverify.py](#src-fverify-py)
- [fwater.py](#src-fwater-py)
- [fwest.py](#src-fwest-py)
- [fyear.py](#src-fyear-py)
- [fzero.py](#src-fzero-py)
- [verify_foundry.py](#src-verify-foundry-py)
- [verify_rates.py](#src-verify-rates-py)

<a id="src-calendar-lean"></a>
## Calendar.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 48000000
set_option maxRecDepth 16000
namespace Foundry

/- Two different statements:
   (1) resolving priorities on a covering DAG by passing obligations;
   (2) quotienting full states by behavioural equivalence (NOT assumed).
   The certificate uses only (1). -/
inductive Continuation {A : Type} (T : A → A → Prop) : A → A → Prop where
  | done {a} : Continuation T a a
  | next {a b c} : T a b → Continuation T b c → Continuation T a c

theorem pricePath {A : Type} (T : A → A → Prop) (due : A → Nat)
    {x y : A} (walk : Continuation T x y)
    (step : ∀ a b, T a b → due a ≤ due b) :
    due x ≤ due y := by
  induction walk with
  | done => exact Nat.le_refl _
  | @next a b c edge _ ih => exact Nat.le_trans (step a b edge) ih

theorem deadline {A : Type} (T : A → A → Prop) (due : A → Nat)
    {x y : A} (walk : Continuation T x y)
    (step : ∀ a b, T a b → due a ≤ due b)
    (t t₀ c f : Nat) (ordered : t₀ ≤ t) (live : f ≤ c)
    (charged : due y + t ≤ f + t₀) : due x ≤ c ∧ t + due x ≤ t₀ + c := by
  have := pricePath T due walk step
  omega

-- If the sensor is only a necessary condition, take a copy AND
-- keep the original. The possibility alone cannot consume it.
theorem uncertain {A : Type} {live grant retained : A → Prop}
    (publish : ∀ a, live a → grant a → retained a)
    (carry : ∀ a, live a → ¬ grant a → retained a)
    {a : A} (h : live a) : retained a := by
  by_cases g : grant a
  · exact publish a h g
  · exact carry a h g

def perk (s m b y : Nat) : Nat :=
  if m ≤ y then min (s+1000) (y+b) else 0
theorem perkMono (s m b x y : Nat) (h : x ≤ y) :
    perk s m b x ≤ perk s m b y := by
  unfold perk
  split <;> split <;> omega
def top (y : Nat) : Nat :=
  max y (max (perk 1288000 1269000 1000 y)
    (max (perk 1288000 1282000 7000 y)
       (max (perk 1328000 1309000 1000 y) (perk 1328000 1322000 7000 y))))
theorem topMono (x y : Nat) (h : x ≤ y) : top x ≤ top y := by
  have p := perkMono 1288000 1269000 1000 x y h
  have q := perkMono 1288000 1282000 7000 x y h
  have r := perkMono 1328000 1309000 1000 x y h
  have t := perkMono 1328000 1322000 7000 x y h
  unfold top
  omega

def move (a b l : Nat) : Prop :=
  (a<10 ∧ b=a+1 ∧ l=4001) ∨
  (10≤a ∧ b=11 ∧ l=3170) ∨
  (a=11 ∧ b=0 ∧ l=0)

inductive Cold : Nat → Nat → Nat → Prop where
  | start {a g} : a<12 → g≤1158000 → Cold 0 a g
  | play {n a g b v l} : Cold n a g → move a b l →
      v ≤ top g + l → Cold (n+1) b v

-- SCHEDULE
def cap (n a : Nat) : Nat := (hours.getD n []).getD a 0
def offer (n a : Nat) : Bool :=
  let v := top (cap n a)
  decide ((a < 10 → v+4001 ≤ cap (n+1) (a+1)) ∧
          (10 ≤ a → v+3170 ≤ cap (n+1) 11) ∧
          (a = 11 → v ≤ cap (n+1) 0))
def later (n a : Nat) : Bool :=
  decide ((n<23 → cap n a<1243000) ∧ (n<27 → cap n a<1254000) ∧
          (n<34 → cap n a<1291000) ∧ cap n a<1307000)

theorem seed : (List.range 12).all (fun a => decide (1158000 ≤ cap 0 a)) = true := by
  decide +kernel
theorem schedule :
    (List.range 38).all (fun k => (List.range 12).all (offer k)) = true := by
  decide +kernel
theorem deadlines :
    (List.range 39).all (fun k => (List.range 12).all (later k)) = true := by
  decide +kernel

theorem fit {n a g : Nat} (run : Cold n a g) (when : n<39) :
    a < 12 ∧ g ≤ cap n a := by
  induction run with
  | @start a g ha hg =>
    have e : 1158000 ≤ cap 0 a := of_decide_eq_true
        (List.all_eq_true.mp seed a (List.mem_range.mpr ha))
    exact ⟨ha,Nat.le_trans hg e⟩
  | @play n a g b v l _ trans bound ih =>
    obtain ⟨ha,hg⟩ := ih (by omega)
    have valid := List.all_eq_true.mp schedule n (List.mem_range.mpr (by omega))
    have charge := List.all_eq_true.mp valid a (List.mem_range.mpr ha)
    change offer n a = true at charge
    unfold offer at charge
    dsimp only at charge
    have three := of_decide_eq_true charge
    have hh := topMono g (cap n a) hg
    rcases trans with ⟨e,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
    · have := three.1 e
      omega
    · have := three.2.1 e
      omega
    · have := three.2.2 e
      omega

theorem noShortClimb {n a g : Nat} (run : Cold n a g) :
    (1243000 ≤ g → 23 ≤ n) ∧ (1254000 ≤ g → 27 ≤ n) ∧
    (1291000 ≤ g → 34 ≤ n) ∧ (1307000 ≤ g → 39 ≤ n) := by
  by_cases early : n<39
  · obtain ⟨ha,hg⟩ := fit run early
    have v := List.all_eq_true.mp deadlines n (List.mem_range.mpr early)
    have q := List.all_eq_true.mp v a (List.mem_range.mpr ha)
    change later n a = true at q
    unfold later at q
    have p := of_decide_eq_true q
    omega
  · omega

theorem afterMotor {n a g h : Nat} (run : Cold n a g) (first : 117 ≤ h) :
    (1243000 ≤ g → 146 ≤ h+6+n) ∧ (1254000 ≤ g → 146 ≤ h+6+n) ∧
    (1291000 ≤ g → 146 ≤ h+6+n) ∧ (1307000 ≤ g → 162 ≤ h+6+n) := by
  have := noShortClimb run
  omega

theorem horizon : 1201^4 < 2085*10^9 ∧ 1201^3 < 179*10^7 ∧
    3705045 < 62*59940 ∧ 2134+3+5+62+7<2212 := by decide
theorem turn {u v : Nat} (hot : (41≤u ∧ 21≤v) ∨ (33≤u ∧ 29≤v)) :
    62≤u+v := by omega
theorem westBill (old already fresh : Nat)
    (base : 197≤old) (offset : 133≤already)
    (cost : old+already≤fresh+110) : 220≤fresh := by omega
~~~~~~

<a id="src-costs-lean"></a>
## Costs.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 48000000
set_option maxRecDepth 16000
namespace Foundry

/- Two different statements:
   (1) resolving priorities on a covering DAG by passing obligations;
   (2) quotienting full states by behavioural equivalence (NOT assumed).
   The certificate uses only (1). -/
inductive Continuation {A : Type} (T : A → A → Prop) : A → A → Prop where
  | done {a} : Continuation T a a
  | next {a b c} : T a b → Continuation T b c → Continuation T a c

theorem pricePath {A : Type} (T : A → A → Prop) (due : A → Nat)
    {x y : A} (walk : Continuation T x y)
    (step : ∀ a b, T a b → due a ≤ due b) :
    due x ≤ due y := by
  induction walk with
  | done => exact Nat.le_refl _
  | @next a b c edge _ ih => exact Nat.le_trans (step a b edge) ih

theorem deadline {A : Type} (T : A → A → Prop) (due : A → Nat)
    {x y : A} (walk : Continuation T x y)
    (step : ∀ a b, T a b → due a ≤ due b)
    (t t₀ c f : Nat) (ordered : t₀ ≤ t) (live : f ≤ c)
    (charged : due y + t ≤ f + t₀) : due x ≤ c ∧ t + due x ≤ t₀ + c := by
  have := pricePath T due walk step
  omega

-- If the sensor is only a necessary condition, take a copy AND
-- keep the original. The possibility alone cannot consume it.
theorem uncertain {A : Type} {live grant retained : A → Prop}
    (publish : ∀ a, live a → grant a → retained a)
    (carry : ∀ a, live a → ¬ grant a → retained a)
    {a : A} (h : live a) : retained a := by
  by_cases g : grant a
  · exact publish a h g
  · exact carry a h g

def perk (s m b y : Nat) : Nat :=
  if m ≤ y then min (s+1000) (y+b) else 0
theorem perkMono (s m b x y : Nat) (h : x ≤ y) :
    perk s m b x ≤ perk s m b y := by
  unfold perk
  split <;> split <;> omega
def top (y : Nat) : Nat :=
  max y (max (perk 1288000 1269000 1000 y)
    (max (perk 1288000 1282000 7000 y)
       (max (perk 1328000 1309000 1000 y) (perk 1328000 1322000 7000 y))))
theorem topMono (x y : Nat) (h : x ≤ y) : top x ≤ top y := by
  have p := perkMono 1288000 1269000 1000 x y h
  have q := perkMono 1288000 1282000 7000 x y h
  have r := perkMono 1328000 1309000 1000 x y h
  have t := perkMono 1328000 1322000 7000 x y h
  unfold top
  omega

def move (a b l : Nat) : Prop :=
  (a<10 ∧ b=a+1 ∧ l=4001) ∨
  (10≤a ∧ b=11 ∧ l=3170) ∨
  (a=11 ∧ b=0 ∧ l=0)

inductive Cold : Nat → Nat → Nat → Prop where
  | start {a g} : a<12 → g≤1158000 → Cold 0 a g
  | play {n a g b v l} : Cold n a g → move a b l →
      v ≤ top g + l → Cold (n+1) b v

def hours : List (List Nat) := [[1158000, 1158000, 1158000, 1158000, 1158000, 1158000, 1158000, 1158000, 1158000, 1158000, 1158000, 1158000], [1158000, 1162001, 1162001, 1162001, 1162001, 1162001, 1162001, 1162001, 1162001, 1162001, 1162001, 1161170], [1161170, 1162001, 1166002, 1166002, 1166002, 1166002, 1166002, 1166002, 1166002, 1166002, 1166002, 1165171], [1165171, 1165171, 1166002, 1170003, 1170003, 1170003, 1170003, 1170003, 1170003, 1170003, 1170003, 1169172], [1169172, 1169172, 1169172, 1170003, 1174004, 1174004, 1174004, 1174004, 1174004, 1174004, 1174004, 1173173], [1173173, 1173173, 1173173, 1173173, 1174004, 1178005, 1178005, 1178005, 1178005, 1178005, 1178005, 1177174], [1177174, 1177174, 1177174, 1177174, 1177174, 1178005, 1182006, 1182006, 1182006, 1182006, 1182006, 1181175], [1181175, 1181175, 1181175, 1181175, 1181175, 1181175, 1182006, 1186007, 1186007, 1186007, 1186007, 1185176], [1185176, 1185176, 1185176, 1185176, 1185176, 1185176, 1185176, 1186007, 1190008, 1190008, 1190008, 1189177], [1189177, 1189177, 1189177, 1189177, 1189177, 1189177, 1189177, 1189177, 1190008, 1194009, 1194009, 1193178], [1193178, 1193178, 1193178, 1193178, 1193178, 1193178, 1193178, 1193178, 1193178, 1194009, 1198010, 1197179], [1197179, 1197179, 1197179, 1197179, 1197179, 1197179, 1197179, 1197179, 1197179, 1197179, 1198010, 1201180], [1201180, 1201180, 1201180, 1201180, 1201180, 1201180, 1201180, 1201180, 1201180, 1201180, 1201180, 1204350], [1204350, 1205181, 1205181, 1205181, 1205181, 1205181, 1205181, 1205181, 1205181, 1205181, 1205181, 1207520], [1207520, 1208351, 1209182, 1209182, 1209182, 1209182, 1209182, 1209182, 1209182, 1209182, 1209182, 1210690], [1210690, 1211521, 1212352, 1213183, 1213183, 1213183, 1213183, 1213183, 1213183, 1213183, 1213183, 1213860], [1213860, 1214691, 1215522, 1216353, 1217184, 1217184, 1217184, 1217184, 1217184, 1217184, 1217184, 1217030], [1217030, 1217861, 1218692, 1219523, 1220354, 1221185, 1221185, 1221185, 1221185, 1221185, 1221185, 1220354], [1220354, 1221031, 1221862, 1222693, 1223524, 1224355, 1225186, 1225186, 1225186, 1225186, 1225186, 1224355], [1224355, 1224355, 1225032, 1225863, 1226694, 1227525, 1228356, 1229187, 1229187, 1229187, 1229187, 1228356], [1228356, 1228356, 1228356, 1229033, 1229864, 1230695, 1231526, 1232357, 1233188, 1233188, 1233188, 1232357], [1232357, 1232357, 1232357, 1232357, 1233034, 1233865, 1234696, 1235527, 1236358, 1237189, 1237189, 1236358], [1236358, 1236358, 1236358, 1236358, 1236358, 1237035, 1237866, 1238697, 1239528, 1240359, 1241190, 1240359], [1240359, 1240359, 1240359, 1240359, 1240359, 1240359, 1241036, 1241867, 1242698, 1243529, 1244360, 1244360], [1244360, 1244360, 1244360, 1244360, 1244360, 1244360, 1244360, 1245037, 1245868, 1246699, 1247530, 1247530], [1247530, 1248361, 1248361, 1248361, 1248361, 1248361, 1248361, 1248361, 1249038, 1249869, 1250700, 1250700], [1250700, 1251531, 1252362, 1252362, 1252362, 1252362, 1252362, 1252362, 1252362, 1253039, 1253870, 1253870], [1253870, 1254701, 1255532, 1256363, 1256363, 1256363, 1256363, 1256363, 1256363, 1256363, 1257040, 1257040], [1257040, 1257871, 1258702, 1259533, 1260364, 1260364, 1260364, 1260364, 1260364, 1260364, 1260364, 1260210], [1260210, 1261041, 1261872, 1262703, 1263534, 1264365, 1264365, 1264365, 1264365, 1264365, 1264365, 1263534], [1263534, 1264211, 1265042, 1265873, 1266704, 1267535, 1268366, 1268366, 1268366, 1268366, 1268366, 1267535], [1267535, 1267535, 1268212, 1269043, 1269874, 1270705, 1271536, 1272367, 1272367, 1272367, 1272367, 1271536], [1272536, 1271536, 1271536, 1272213, 1274044, 1274875, 1275706, 1276537, 1277368, 1277368, 1277368, 1276537], [1277537, 1277537, 1276537, 1276537, 1277214, 1279045, 1279876, 1280707, 1281538, 1282369, 1282369, 1281538], [1282538, 1282538, 1282538, 1281538, 1281538, 1282215, 1284046, 1284877, 1285708, 1286539, 1293001, 1292170], [1292170, 1293001, 1293001, 1293001, 1286539, 1286539, 1293001, 1293001, 1293001, 1293001, 1293001, 1296171], [1296171, 1296171, 1297002, 1297002, 1297002, 1293001, 1293001, 1297002, 1297002, 1297002, 1297002, 1299341], [1299341, 1300172, 1300172, 1301003, 1301003, 1301003, 1297002, 1297002, 1301003, 1301003, 1301003, 1302511], [1302511, 1303342, 1304173, 1304173, 1305004, 1305004, 1305004, 1301003, 1301003, 1305004, 1305004, 1305681]]
def cap (n a : Nat) : Nat := (hours.getD n []).getD a 0
def offer (n a : Nat) : Bool :=
  let v := top (cap n a)
  decide ((a < 10 → v+4001 ≤ cap (n+1) (a+1)) ∧
          (10 ≤ a → v+3170 ≤ cap (n+1) 11) ∧
          (a = 11 → v ≤ cap (n+1) 0))
def later (n a : Nat) : Bool :=
  decide ((n<23 → cap n a<1243000) ∧ (n<27 → cap n a<1254000) ∧
          (n<34 → cap n a<1291000) ∧ cap n a<1307000)

theorem seed : (List.range 12).all (fun a => decide (1158000 ≤ cap 0 a)) = true := by
  decide +kernel
theorem schedule :
    (List.range 38).all (fun k => (List.range 12).all (offer k)) = true := by
  decide +kernel
theorem deadlines :
    (List.range 39).all (fun k => (List.range 12).all (later k)) = true := by
  decide +kernel

theorem fit {n a g : Nat} (run : Cold n a g) (when : n<39) :
    a < 12 ∧ g ≤ cap n a := by
  induction run with
  | @start a g ha hg =>
    have e : 1158000 ≤ cap 0 a := of_decide_eq_true
        (List.all_eq_true.mp seed a (List.mem_range.mpr ha))
    exact ⟨ha,Nat.le_trans hg e⟩
  | @play n a g b v l _ trans bound ih =>
    obtain ⟨ha,hg⟩ := ih (by omega)
    have valid := List.all_eq_true.mp schedule n (List.mem_range.mpr (by omega))
    have charge := List.all_eq_true.mp valid a (List.mem_range.mpr ha)
    change offer n a = true at charge
    unfold offer at charge
    dsimp only at charge
    have three := of_decide_eq_true charge
    have hh := topMono g (cap n a) hg
    rcases trans with ⟨e,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
    · have := three.1 e
      omega
    · have := three.2.1 e
      omega
    · have := three.2.2 e
      omega

theorem noShortClimb {n a g : Nat} (run : Cold n a g) :
    (1243000 ≤ g → 23 ≤ n) ∧ (1254000 ≤ g → 27 ≤ n) ∧
    (1291000 ≤ g → 34 ≤ n) ∧ (1307000 ≤ g → 39 ≤ n) := by
  by_cases early : n<39
  · obtain ⟨ha,hg⟩ := fit run early
    have v := List.all_eq_true.mp deadlines n (List.mem_range.mpr early)
    have q := List.all_eq_true.mp v a (List.mem_range.mpr ha)
    change later n a = true at q
    unfold later at q
    have p := of_decide_eq_true q
    omega
  · omega

theorem afterMotor {n a g h : Nat} (run : Cold n a g) (first : 117 ≤ h) :
    (1243000 ≤ g → 146 ≤ h+6+n) ∧ (1254000 ≤ g → 146 ≤ h+6+n) ∧
    (1291000 ≤ g → 146 ≤ h+6+n) ∧ (1307000 ≤ g → 162 ≤ h+6+n) := by
  have := noShortClimb run
  omega

theorem horizon : 1201^4 < 2085*10^9 ∧ 1201^3 < 179*10^7 ∧
    3705045 < 62*59940 ∧ 2134+3+5+62+7<2212 := by decide
theorem turn {u v : Nat} (hot : (41≤u ∧ 21≤v) ∨ (33≤u ∧ 29≤v)) :
    62≤u+v := by omega
theorem westBill (old already fresh : Nat)
    (base : 197≤old) (offset : 133≤already)
    (cost : old+already≤fresh+110) : 220≤fresh := by omega

abbrev Tariff := Nat × Nat × Nat × Nat
def casesPay : List Tariff := [(254, 326, 255, 298),
 (254, 327, 255, 298),
 (256, 326, 257, 300),
 (307, 328, 308, 315),
 (280, 328, 281, 288),
 (305, 326, 306, 313),
 (286, 326, 287, 294),
 (305, 326, 306, 313),
 (334, 349, 335, 342),
 (330, 345, 331, 338)]

def meets (t : Tariff) : Bool :=
  decide (254 ≤ t.1 ∧ 326 ≤ t.2.1 ∧ 255 ≤ t.2.2.1 ∧ 286 ≤ t.2.2.2)
theorem allFees : casesPay.all meets = true := by decide +kernel
theorem perCase {a b c d : Nat} (h : (a,b,c,d) ∈ casesPay) :
    254 ≤ a ∧ 326 ≤ b ∧ 255 ≤ c ∧ 286 ≤ d :=
  of_decide_eq_true (List.all_eq_true.mp allFees _ h)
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

def arrival : List Nat := [0, 226, 295, 366, 326, 263, 336, 336, 408, 336, 336, 407, 488, 367, 367, 396, 367, 300, 373, 373, 397, 384, 404, 468, 373, 337, 373, 373, 373, 373, 404, 373, 448, 529, 549, 610, 552, 567, 408, 428, 437, 492, 506, 447, 445, 531, 455, 524, 570, 577, 590, 565, 618, 608, 722, 577, 593, 533, 608, 504, 478, 579, 545, 628, 568, 521, 618, 646, 652, 647, 606, 659, 654, 574, 649, 626, 640, 586, 722, 609, 643, 667, 650]
def toll (i : Nat) : Nat := arrival.getD i 0
def routes : List Edge := [
  (0, 1, 226),
  (0, 2, 295),
  (0, 3, 366),
  (0, 4, 326),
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
  (35, 51, 41),
  (35, 52, 41),
  (35, 53, 41),
  (35, 54, 112),
  (35, 55, 41),
  (36, 1, 0),
  (36, 22, 41),
  (36, 49, 41),
  (36, 56, 41),
  (36, 57, 41),
  (36, 55, 41),
  (37, 1, 0),
  (37, 49, 41),
  (37, 51, 41),
  (37, 58, 41),
  (37, 53, 41),
  (38, 1, 0),
  (38, 13, 41),
  (38, 44, 55),
  (38, 21, 48),
  (39, 1, 0),
  (39, 22, 41),
  (39, 59, 76),
  (40, 1, 0),
  (40, 13, 41),
  (40, 22, 41),
  (40, 60, 41),
  (40, 16, 41),
  (41, 1, 0),
  (41, 22, 41),
  (41, 49, 87),
  (41, 61, 87),
  (41, 57, 41),
  (41, 55, 87),
  (42, 1, 0),
  (42, 62, 41),
  (42, 51, 61),
  (42, 63, 122),
  (42, 64, 64),
  (42, 55, 79),
  (43, 1, 0),
  (43, 13, 41),
  (43, 22, 41),
  (43, 40, 41),
  (43, 45, 84),
  (44, 1, 0),
  (44, 22, 41),
  (44, 65, 76),
  (45, 1, 0),
  (45, 22, 41),
  (45, 49, 46),
  (45, 66, 87),
  (45, 57, 41),
  (45, 55, 46),
  (46, 1, 0),
  (46, 13, 41),
  (46, 22, 41),
  (46, 40, 41),
  (46, 45, 76),
  (47, 1, 0),
  (47, 62, 41),
  (47, 51, 61),
  (47, 67, 122),
  (47, 64, 64),
  (47, 55, 79),
  (48, 1, 0),
  (48, 49, 41),
  (48, 51, 41),
  (48, 68, 82),
  (48, 53, 41),
  (48, 55, 41),
  (49, 1, 0),
  (49, 22, 41),
  (49, 52, 41),
  (50, 1, 0),
  (50, 49, 41),
  (50, 51, 41),
  (50, 69, 57),
  (50, 53, 41),
  (50, 55, 41),
  (51, 1, 0),
  (51, 49, 41),
  (51, 70, 41),
  (52, 1, 0),
  (52, 49, 41),
  (52, 51, 41),
  (52, 71, 41),
  (52, 53, 41),
  (52, 55, 41),
  (53, 1, 0),
  (53, 22, 41),
  (53, 49, 41),
  (53, 52, 41),
  (53, 57, 41),
  (53, 55, 41),
  (55, 1, 0),
  (55, 49, 41),
  (55, 51, 41),
  (55, 52, 41),
  (55, 53, 41),
  (56, 1, 0),
  (56, 49, 41),
  (56, 51, 41),
  (56, 72, 61),
  (56, 53, 41),
  (56, 55, 41),
  (57, 1, 0),
  (57, 13, 41),
  (57, 22, 41),
  (57, 40, 41),
  (57, 73, 41),
  (58, 1, 0),
  (58, 49, 41),
  (58, 51, 41),
  (58, 74, 41),
  (58, 53, 41),
  (58, 55, 41),
  (59, 1, 0),
  (59, 62, 41),
  (59, 51, 61),
  (59, 75, 122),
  (59, 64, 64),
  (59, 55, 79),
  (60, 1, 0),
  (60, 13, 41),
  (60, 22, 41),
  (60, 40, 41),
  (60, 45, 76),
  (61, 1, 0),
  (61, 49, 41),
  (61, 51, 41),
  (61, 76, 61),
  (61, 53, 41),
  (61, 55, 41),
  (62, 1, 0),
  (62, 22, 41),
  (62, 77, 41),
  (63, 1, 0),
  (63, 51, 41),
  (63, 52, 41),
  (63, 53, 41),
  (63, 78, 99),
  (63, 55, 41),
  (64, 1, 0),
  (64, 22, 41),
  (64, 49, 41),
  (64, 79, 41),
  (64, 57, 41),
  (64, 55, 41),
  (65, 1, 0),
  (65, 62, 41),
  (65, 51, 61),
  (65, 80, 122),
  (65, 64, 64),
  (65, 55, 79),
  (66, 1, 0),
  (66, 49, 41),
  (66, 51, 41),
  (66, 81, 49),
  (66, 53, 41),
  (66, 55, 41),
  (67, 1, 0),
  (67, 51, 41),
  (67, 52, 41),
  (67, 53, 41),
  (67, 78, 99),
  (67, 55, 41),
  (68, 1, 0),
  (68, 51, 41),
  (68, 52, 41),
  (68, 53, 41),
  (68, 78, 83),
  (68, 55, 41),
  (69, 1, 0),
  (69, 51, 41),
  (69, 52, 41),
  (69, 53, 41),
  (69, 78, 75),
  (69, 55, 41),
  (70, 1, 0),
  (70, 49, 41),
  (70, 51, 41),
  (70, 71, 57),
  (70, 53, 41),
  (70, 55, 41),
  (71, 1, 0),
  (71, 51, 41),
  (71, 52, 41),
  (71, 53, 41),
  (71, 78, 63),
  (71, 55, 41),
  (72, 1, 0),
  (72, 51, 41),
  (72, 52, 41),
  (72, 53, 41),
  (72, 78, 83),
  (72, 55, 41),
  (73, 1, 0),
  (73, 22, 41),
  (73, 49, 46),
  (73, 52, 46),
  (73, 57, 41),
  (73, 55, 46),
  (74, 1, 0),
  (74, 51, 41),
  (74, 52, 41),
  (74, 53, 41),
  (74, 78, 75),
  (74, 55, 41),
  (75, 1, 0),
  (75, 51, 41),
  (75, 52, 41),
  (75, 53, 41),
  (75, 78, 99),
  (75, 55, 41),
  (76, 1, 0),
  (76, 51, 41),
  (76, 52, 41),
  (76, 53, 41),
  (76, 78, 83),
  (76, 55, 41),
  (77, 1, 0),
  (77, 49, 41),
  (77, 51, 41),
  (77, 71, 82),
  (77, 53, 41),
  (77, 55, 41),
  (79, 1, 0),
  (79, 49, 41),
  (79, 51, 41),
  (79, 82, 41),
  (79, 53, 41),
  (79, 55, 41),
  (80, 1, 0),
  (80, 51, 41),
  (80, 52, 41),
  (80, 53, 41),
  (80, 78, 99),
  (80, 55, 41),
  (81, 1, 0),
  (81, 51, 41),
  (81, 52, 41),
  (81, 53, 41),
  (81, 78, 69),
  (81, 55, 41),
  (82, 1, 0),
  (82, 51, 41),
  (82, 52, 41),
  (82, 53, 41),
  (82, 78, 83),
  (82, 55, 41)]

theorem fixedTable : Prices toll routes = true := by decide +kernel
theorem door {v t : Nat} (h : Travel routes v t) (j : v=54 ∨ v=78) : 722 ≤ t := by
  have a := paid toll (by rfl) fixedTable h
  rcases j with rfl|rfl
  · exact a
  · exact a
theorem total (a b c d i : Nat) (via : Travel routes i c) (k : i=54 ∨ i=78)
    (first : 772≤a) (inlet : 157≤b) (tail : 882≤d) :
    2533 ≤ a+b+c+d := by
  have h := door via k
  omega
theorem west (a b c d i : Nat) (via : Travel routes i c) (k : i=54 ∨ i=78)
    (first : 772≤a) (inlet : 157≤b) (tail : 950≤d) :
    2601 ≤ a+b+c+d := by
  have h := door via k
  omega
theorem time : 2533*17=43061 ∧ 2601*17=44217 ∧ 2887-2533=354 := by decide
~~~~~~

<a id="src-fattach-py"></a>
## fattach.py

[回到本节](README.md)

~~~~~~python
"""Don't pay the prefix again. Carry *actual obligations*, including
those whose representative did not increase the next cell."""
from fcore import *
def receiptF(s,r):
    need(r,'reissue via scalar')
    shifted=chan.inject(s,'    nextF.init((string(argv[1])',r'''    wireF.open(string(argv[1])+".outgoing",ios::binary);
    req(wireF.good(),"open packet");
    nextF.init((string(argv[1])''')
    shifted=chan.inject(shifted,'AtlasL inL,warrant,nextF;',r'''AtlasL inL,warrant,nextF;
ofstream wireF; uint64_t wiresF=0;''')
    shifted=chan.inject(shifted,'if(!nextF.limit(x,y,q,b))return;',r'''if(!nextF.limit(x,y,q,b))return;
        wireF.write((char*)&key,8);wireF.write((char*)&b,48);
        wiresF++;''')
    shifted=chan.inject(shifted,'    cout<<"Cleared "',r'''    wireF.close();
    req(wiresF==exits&&wireF.good(),"all terminal handovers");
    cout<<"Cleared "''')
    return shifted
def exportF(d,k,r):
    terminal=int(r.splitlines()[-1].split()[-1])
    p=d/'ground.outgoing';t=FT/(k+'.ammo')
    need(p.stat().st_size==56*terminal,'length')
    if t.exists():need(sh(t)==sh(p),'agreement')
    else:p.replace(t)
    print('ship',k,terminal,sh(t),flush=True)
class MintF(EmitF):
    def __init__(self,base):
        super().__init__(base)
        self.run=partial(self.run,land=exportF)
def releaseF(text):
    form,extra=text.split('~')
    x,y,opts,k,v=map(int,extra.split('.'))
    def profile(s,r):return viz(s,r)
    viz=lens_wrapF(opts,k,v,x,y)
    def prime(s,r):
        # The target atlas has not been declared by crawlF until the
        # 'seal' return. Hook before the name expansion.
        w=viz(s,r)
        return receiptF(w.replace('AtlasL inL,warrant;', 'AtlasL inL,warrant,nextF;'),r).replace('AtlasL inL,warrant,nextF;', 'AtlasL inL,warrant;')
    return FunctionType(rootF.__code__,dict(rootF.__globals__,closedF=prime,WindowF=MintF),'primary')(form)
def lens_wrapF(opts,k,v,x,y):
    def profile(s,r):
        p=firstF(fallF(s,opts),k)
        p=supplyF(publishF(p,r,y),x)
        if v:p=curveF(p,r)
        return p
    return profile
if __name__=='__main__':
    for z in sys.argv[1:]:releaseF(z)
~~~~~~

<a id="src-fau-py"></a>
## fau.py

[回到本节](README.md)

~~~~~~python
"""Attribute dates to true enrollment prices in static 6b."""
from floft import *
AUD={
 'oak0':('B_146_67_0_2_7-105_1180_105_440_105','bal0b',None),
 'oak1':('B_146_67_3_2_7-105_1180_105_440_105',None,'oak0'),
 'ash':('A_161_67_1_2_7-105_1180_105_440_105',None,None),
 'ebb':('E_145_67_2_2_7-105_1180_105_440_105',None,None)}
def pitF(k):
    pos,tag,prior=AUD[k]
    n,m,s,g,_=priceF(pos)
    def pay(d,mode):
        q=reyearF('read')
        p=d/'grid.arm';p.write_bytes(gzip.decompress((FS/'year.gz').read_bytes()))
        need(sh(p)==q['raw'],'root year')
        return dict(source=q['raw'],data=q['entries'],calendar=pos)
    return n,m,mk.redH(s),g,tag,prior,pay,None
if __name__=='__main__':
    for k in sys.argv[2:] or list(AUD):judgeF(k,sys.argv[1],pitF)
~~~~~~

<a id="src-fbase-py"></a>
## fbase.py

[回到本节](README.md)

~~~~~~python
"""Use Windlass as the exact previous bill. Keep new price experiments wholly distinct."""
from pathlib import Path
import sys
FD=Path(__file__).resolve().parent
sys.path.insert(0,str(FD.parent/'windlass8'))
from wtoll import *
QD=P/'quarry6';EC=P/'chicane6c';VA=P/'vault6';RC=P/'ridge6c'
FT=FD/'work';FT.mkdir(exist_ok=True)
def priorF():
    need(sh(WI/'certificate.json')=='7816f4eb7f17c7b030e9d77c665e667c21fc373852c1a45d8aac433e21cd7a52','baseline')
    return cert('windlass8')
def graphF():
    b,p=graphW()
    return b,p+addW()
def proposeF(abc,extra=()):
    b,p=graphF()
    d=b.bump(p,dict(zip(('upper','western','reverse'),abc)))
    return d+[(tuple(j.split()),'row'+str(i),x)for i,(j,x)in enumerate(extra)]
def showF(abc,extra=(),m=7):
    b,p=graphF()
    z=b.menu(b.build(proposeF(abc,extra)))
    print(' '.join(f'{d}:{k}' for d,k,*_ in z[:m]))
def onF(abc,extra=(),lim=750):
    b,p=graphF()
    g0=b.build(proposeF(abc,extra))
    d=b.sweep(g0);o=[]
    def dfs(k,delta,p,seen):
        if k==('9',):o.append((delta,p));return
        if delta+d[k][0]>lim:return
        for dst,w,v,n in g0[k]:
            if dst not in seen:dfs(dst,w+v+delta,p+' '+dst[-1]+':'+str(v),seen|{dst})
    dfs(('@',),0,'',{('@',)})
    return sorted(o)
if __name__=='__main__':
    b,p=graphF()
    need(json.loads(json.dumps(b.duel(p)['proof']))==priorF()['monitor']['dfa']['proof'],'table')
    for n in (0,10,20,30,50):showF((314+n,275+n,248+n),m=4)
~~~~~~

<a id="src-fbound-py"></a>
## fbound.py

[回到本节](README.md)

~~~~~~python
from fharbor import *
def diagF(job):
    n,m,s,g,t=portF(job)
    head='req(a.r>=-HI&&a.l>=-HI&&a.r<=HI&&a.l<=HI&&a.u>=-14400&&a.u<=17400&&a.d<=14400&&a.d>=-17400&&a.u+a.d>=0,"enclosure width");'
    s=chan.inject(s,head,r'''if(!(a.r>=-HI&&a.l>=-HI&&a.r<=HI&&a.l<=HI&&a.u>=-14400&&a.u<=17400&&a.d<=14400&&a.d>=-17400&&a.u+a.d>=0)){
            cerr<<"key="<<X(key)<<" "<<Y(key)<<" "<<phase(key)<<" "<<int(a.clk)<<" "<<int(a.charged)<<" "<<a.r<<" "<<a.l<<" "<<a.u<<" "<<a.d<<" "<<a.ax<<" "<<a.bx<<" "<<a.ay<<" "<<a.by<<endl;
            exit(4);
        }''')
    return n,m,s,g,t
if __name__=='__main__':
    for a in sys.argv[1:]:frameF(a,diagF)
~~~~~~

<a id="src-fcap-py"></a>
## fcap.py

[回到本节](README.md)

~~~~~~python
"""C after all heat has decayed. Study which inventory bits matter to an ascent."""
from fharbor import *
def peakF(n,j=0,m=67,sty=0):
    n,j,m,sty=map(int,(n,j,m,sty))
    n,m,s,g=mk.rimQ(f'{n}_{m}_{sty}')
    if j&1:s=safeW(tiltL(s))
    if j&2:s=chan.inject(s,'        a.grace=5;', '        a.grace=0;')
    if j&4:
        s=chan.inject(s,'        if(y<=98){','''        a.charged=c;
        if(c&&y<=98)continue;
        if(y<=98){''')
        s=chan.inject(s,'        a.clk=0;a.vy(0);','''        if(c)continue;
        a.clk=0;a.vy(0);''')
    if j&8:
        # hypothetical: even the normals have no charge
        s=chan.inject(s,'for(int c:{0,1}){','for(int c:{0}){')
    if j&16:
        s=chan.inject(s,'a.r=30000;a.l=30000;', 'a.r=525*XS;a.l=525*XS;')
        s=chan.inject(s,'a.wr[i]=30000,a.wl[i]=30000;', 'a.wr[i]=525*XS,a.wl[i]=525*XS;')
    if j&32:
        s=chan.inject(s,'a.attack=a.extra=a.i2=18;', 'a.attack=a.extra=a.i2=0;')
        s=chan.inject(s,'a.high=14;', 'a.high=0;')
    if j&64:s=chan.inject(s,'b.vx(0);b.zap();','b.vx(0);b.zap();b.high=0;b.jump=0;b.kick=0;b.half=0;')
    return n,m,s,g
def trialCap(code):
    tag,arg=code.split(':')
    n,m,s,g=peakF(*arg.split('_'))
    return q.trialsH(tag,n,m,s,folder=FT,footprint=g,hist=tag.endswith('h'),timeout=320)
if __name__=='__main__':
    for a in sys.argv[1:]:trialCap(a)
~~~~~~

<a id="src-fcensus-py"></a>
## fcensus.py

[回到本节](README.md)

~~~~~~python
"""Explore dated pressure margins on a given conjunction. Count only diagnostic
origins (not true paths), and feed the independent scalar certificate afterwards."""
from fcoal import *
def attachF(s,m=0):
    code='    terminal();\n    if(victory<0){victory=parent;finalKey=address(x,y,q,a,0);finalA=a;}'
    s=chan.inject(s,'namespace Future {','''namespace Future {
    unsigned long long ntally[8][13];
    int margins[2]={-30,-30};
''')
    s=chan.inject(s,code,'    ++Future::ntally[q][t-105];\n'+code)
    s=chan.inject(s,'if(!Future::owes(u,h,q,a,t))return;','''if(!Future::owes(u,h,q,a,t))return;
    for(auto&p:Future::bids(u,h,q)){
        if((t<110)!=bool(p.a.charged))continue;
        if(p.a.mark!=a.mark||(dash(q)&&p.a.clk!=a.clk))continue;
        if(a.r+p.a.l+XS<0||a.l+p.a.r+XS<0||a.u+p.a.d+YS<0||a.d+p.a.u+YS<0)continue;
        Future::margins[p.a.jump]=max(Future::margins[p.a.jump],p.until-t);
    }''')
    s=chan.inject(s,'p.until<t||p.a.mark!=a.mark','p.until<t||(t<110)!=bool(p.a.charged)||p.a.mark!=a.mark')
    s=chan.inject(s, '    if(recordArcs)finishArcs(src->z.size());',r'''    for(auto&R:Future::ntally){cout<<"X";for(auto x:R)cout<<' '<<x;cout<<'\n';}
    cout<<"Margin "<<Future::margins[0]<<' '<<Future::margins[1]<<endl;
    if(recordArcs)finishArcs(src->z.size());''')
    return s
def rateAllF(r='ta-0-0'):
    res=[]
    for w,lo,hi,c in bandsF(r):
        raw=postF([(w,lo,200,c)])
        raw['charged']=int(hi<110);raw['jump']=int('V'in w)
        res.append(raw)
    return np.concatenate(res)
def enrollF(base,request):
    b=WindowF(base)
    b.run=partial(b.run,ask=rateAllF(request))
    # Extra marker columns are for this diagnostic run only.
    rows=rateAllF(request)
    return b,lambda s:attachF(matchF(s,len(rows),0,105))
def flightF(cmd):
    def profile(s,r,gap):return publishF(s,r,gap)
    a=FunctionType(crawlF.__code__,dict(crawlF.__globals__,buildMatchF=enrollF),'preparer')
    # Change the same binding in forgeF used to call the generating function.
    return FunctionType(forgeF.__code__,dict(forgeF.__globals__,buildMatchF=enrollF,crawlF=a),'fly')(cmd)
if __name__=='__main__':
    for v in sys.argv[1:]:flightF(v)
~~~~~~

<a id="src-fcheck-py"></a>
## fcheck.py

[回到本节](README.md)

~~~~~~python
"""Arithmetic kernels; see COSTS.md for the simulation relation."""
from ffare import *
def genCrownF():
    b=menuF()['dfa']['proof']
    eras=(FD/'Calendar.lean').read_text(encoding='utf8')
    s=chan.inject(eras,'-- SCHEDULE','def hours : List (List Nat) := '+str(scheduleF(1158,38)))
    rows=list(tiersF().values())
    s+='\nabbrev Tariff := Nat × Nat × Nat × Nat\n'
    s+='def casesPay : List Tariff := ['+',\n '.join(str(tuple(v))for v in rows)+']\n'
    s+="""
def meets (t : Tariff) : Bool :=
  decide (254 ≤ t.1 ∧ 326 ≤ t.2.1 ∧ 255 ≤ t.2.2.1 ∧ 286 ≤ t.2.2.2)
theorem allFees : casesPay.all meets = true := by decide +kernel
theorem perCase {a b c d : Nat} (h : (a,b,c,d) ∈ casesPay) :
    254 ≤ a ∧ 326 ≤ b ∧ 255 ≤ c ∧ 286 ≤ d :=
  of_decide_eq_true (List.all_eq_true.mp allFees _ h)
"""
    r=(P/'ramp8'/'Rules.lean').read_text(encoding='utf8')
    s+=r[r.index('abbrev Edge :='):]+'\n'
    s+='def arrival : List Nat := '+str(b['pay'])+'\n'
    s+='def toll (i : Nat) : Nat := arrival.getD i 0\n'
    s+='def routes : List Edge := [\n  '+',\n  '.join(str(tuple(a)) for a in b['edges'])+']\n'
    s+="""
theorem fixedTable : Prices toll routes = true := by decide +kernel
theorem door {v t : Nat} (h : Travel routes v t) (j : v=54 ∨ v=78) : 722 ≤ t := by
  have a := paid toll (by rfl) fixedTable h
  rcases j with rfl|rfl
  · exact a
  · exact a
theorem total (a b c d i : Nat) (via : Travel routes i c) (k : i=54 ∨ i=78)
    (first : 772≤a) (inlet : 157≤b) (tail : 882≤d) :
    2533 ≤ a+b+c+d := by
  have h := door via k
  omega
theorem west (a b c d i : Nat) (via : Travel routes i c) (k : i=54 ∨ i=78)
    (first : 772≤a) (inlet : 157≤b) (tail : 950≤d) :
    2601 ≤ a+b+c+d := by
  have h := door via k
  omega
theorem time : 2533*17=43061 ∧ 2601*17=44217 ∧ 2887-2533=354 := by decide
"""
    return s
def logicF(write=False):
    s=genCrownF()
    dest=FD/'Costs.lean'
    if write:dest.write_bytes(s.encode())
    need(dest.read_bytes()==s.encode(),'literal transfer')
    return chan.panes.proofs(write,FD,'Costs.lean','Foundry')
if __name__=='__main__':print(len(logicF('write'in sys.argv)))
~~~~~~

<a id="src-fcheckpt-py"></a>
## fcheckpt.py

[回到本节](README.md)

~~~~~~python
"""Diagnostic early rays. These do not print a price for the final door."""
from fmouth import *
def witnessF(h,goal,sty,key,act):
    n,v,k,t=map(int,(h,sty,key,act))
    n,m,s,g=rollF(n,t,64,v,3)
    s=firstF(s,k)
    goals={'red':'x>=157&&y<=122','blue':'x>=155&&y<=118','slat':'x>=213&&y<=118','lip':'x>252&&y<=104','hot':'x>=230&&y<=112&&a.charged&&a.r>=270*XS'}
    cond=goals[goal]
    s=chan.inject(s,'    if(false){','    if('+cond+'){')
    s=between(s,'    if(n<=18){','    if(!permitted(x,y,q,a))return;', '    if(y>129+4*n+20)return;\n')
    return n,m,s,g
if __name__=='__main__':
    for spec in sys.argv[1:]:
        multiF(spec,witnessF,seal=fseal)
~~~~~~

<a id="src-fclamp-py"></a>
## fclamp.py

[回到本节](README.md)

~~~~~~python
from fring import *
import port_wings as op
def clampF(job):
    n,v,m,k=map(int,job.split('_'))
    s=op.guardP('AL',n,v,m).source
    if k&1:s=safeW(tiltL(s))
    if k&2:s=q.slopeV(s)
    if k&4:s=chan.inject(s,'    if(mode&2)key|=','''    if(x<182){
        key|=K(a.d>=0)<<58;
        key|=K(a.leg+2*a.i1)<<55;
        if(a.r>900)key|=K(min(31,1+(a.r-900)/120))<<38;
        if(a.high)key|=K(a.high)<<50;
    }
    if(mode&2)key|=''')
    return n,m,s,op.stoneP(),None
if __name__=='__main__':
    for s in sys.argv[1:]:trailF(s,clampF)
~~~~~~

<a id="src-fclock-py"></a>
## fclock.py

[回到本节](README.md)

~~~~~~python
"""Eagerness sensitivities inside the two motion-free portions of 6b."""
from fpledge import *
import numpy as np
def tuneB(s,mask):
    opts=int(mask)
    words=[]
    if opts&1:words.append('''    if(channel>1110&&x>=52){
        key|=K(min(63,1+(channel-1110)/184))<<42;
        key|=K(bool(a.half||a.jump))<<37;
        if(x<136)key|=K(a.clk/4)<<38;
    }''')
    if opts&2:words.append('''    if(channel>1360){
        key|=K(a.half>0)<<52;
        key|=K(a.leg+2*a.i1)<<55;
        key|=K(a.u>=0)<<58;
        if(x<=144)key|=K(a.ay/1120)<<49;
    }''')
    if opts&4:words.append('''    if(x<=74&&y>=200){
        key|=K(a.clk)<<38;
        if(a.r>1500)key|=K(min(63,1+(a.r-1500)/126))<<42;
        key|=K(a.leg+2*a.i1)<<55;
        key|=K(a.u>0)<<58;
    }''')
    if opts&8:words.append('''    if(x>=126&&y<=270){
        key|=K(bool(a.jump||a.half))<<37;
        if(channel>1620)key|=K(min(63,1+(channel-1620)/164))<<42;
        key|=K(a.u>0)<<58;
    }''')
    return chan.inject(s,'    if(day<=6)key|=', '    [[maybe_unused]] int channel=max<int>(a.r,a.wr[0]);\n'+'\n'.join(words)+'\n    if(day<=6)key|=')
def timedF(task):
    job,sig=task.split('/')
    n,m,s,g=windowF(job)
    return n,m,tuneB(s,sig),g
def pitchF(task):
    n,m,s,g=timedF(task.replace('+',':'))
    def send(d):(d/'grid.arm').write_bytes(yearF())
    return n,m,s,g,send
def splitsF(task):
    job,sig=task.split('/')
    n,m,s,g,t=priceF(job)
    return n,m,tuneB(s,sig),g,t
budgetF=FunctionType(costF.__code__,dict(costF.__globals__,unpricedF=timedF),costF.__name__,costF.__defaults__)
seekF=FunctionType(paidF.__code__,dict(paidF.__globals__,windowCostF=budgetF),paidF.__name__,paidF.__defaults__)
if __name__=='__main__':
    for u in sys.argv[1:]:
        if u.startswith('@'):seekF(u[1:])
        elif '+' in u:trailF(u,pitchF)
        else:trailF(u,splitsF)
~~~~~~

<a id="src-fcoal-py"></a>
## fcoal.py

[回到本节](README.md)

~~~~~~python
"""Separate budget clocks from spatial texture and support publication."""
from fslit import *
def publishF(s,review,gap=2):
    # The input clock remains the original one.
    s=closedF(s,review)
    tick='(true)'if gap==1 else f'((day-1)%{gap}==0)'
    if review:
        s=chan.inject(s,'&&screen(day-1)&&!warrant.includes','&&'+tick+'&&!warrant.includes')
    else:
        s=chan.inject(s,'if(!screen(day-1))return;',f'if(!{tick})return;')
        s=chan.inject(s,'if(!screen(t-1)){',f'if((t-1)%{gap}!=0)'+ '{')
    return s
def supplyF(s,gap):
    if gap==6:return s
    s=chan.inject(s,'&&screen(day-1)&&inL.active',f'&&(day-1)%{gap}==0&&inL.active')
    s=chan.inject(s,'screen(day)&&!inL.allowed',f'day%{gap}==0&&!inL.allowed')
    return s
def shapeF(s,key):
    blocks=[]
    if key&1:blocks.append('''    if(x>=202&&y<=131&&channel>=1030){
        flags|=1+2+8+16;
        key|=K(a.wr[2]>0)<<34;
        key|=K(a.d>=0)<<35;
        key|=K(a.u>0)<<36;
        key|=K(a.jump)<<48;
        key|=K(a.ay/1280)<<52;
        key|=K(a.leg+2*a.i1)<<55;
        key|=K(min(63,1+(channel-1030)/78))<<42;
    }''')
    if key&2:blocks.append('''    if(x>=146&&x<=252&&y<=138){
        flags|=1+2+8+16;
        key|=K(a.d>=0)<<35;
        key|=K(bool(a.high))<<36;
        key|=K(a.i1+2*a.leg)<<55;
        key|=K(a.attack>0)<<61;
        if(channel>630)key|=K(1+min(62,(channel-630)/124))<<42;
    }''')
    if key&4:blocks.append('''    if(x>=252&&channel>1240){
        flags|=1+2+8+16;
        key|=K(a.ax/1201)<<52;
        key|=K(a.ay/1201)<<55;
        key|=K(min(63,1+max(0,channel-1420)/36))<<42;
        key|=K(a.d>0)<<54;
        key|=K(a.jump)<<48;
    }''')
    if key&8:blocks.append('''    if(y<160&&x>=92&&x<=190){
        flags|=1+2+8+128;
        if(channel>660)flags|=16+32;
        key|=K(a.high)<<49;
        key|=K(a.attack>0)<<54;
        key|=K(a.leg+2*a.i1)<<55;
    }''')
    s=chan.inject(s,'    if((flags&1)||ph==1)key|=','\n'.join(blocks)+'\n    if((flags&1)||ph==1)key|=')
    return s
def forgeF(call):
    # Support tag digits input gap, output gap, partition.
    core,dist=call.rsplit('/',1)
    x,y,t=map(int,dist.split('.'))
    def profile(s,r):
        s=shapeF(s,t)
        return supplyF(publishF(s,r,y),x)
    return FunctionType(crawlF.__code__,dict(crawlF.__globals__,closedF=profile),'coal')(core)
if __name__=='__main__':
    for k in sys.argv[1:]:forgeF(k)
~~~~~~

<a id="src-fcontrol-py"></a>
## fcontrol.py

[回到本节](README.md)

~~~~~~python
"""A complete chapter and a paid H boarding (positive), a zero boundary
ablation and a one-packet erasure (negative). All run only offline."""
from ffull import *
from fnumber import programClockF
from qbase import g
def digestControlF():
    start=g.join(g.ROW[:8],enter_after_last=True)
    positions=[['4,R,D,X',f'{39+j},R']for j in range(8,16)]
    paths=[start+v for v in positions]+[start+v+['1,R,J']for v in positions]
    film=g.join(g.ROW)
    opts=dict(track=['ZipMover'],player=True,time=True,stop_on_room=False)
    pre,ref,*z=g.runs([dict(opts,inputs=q)for q in [start,film]+paths])
    need(ref['events'][-1][1:]==['cutscene','end_city']and ref['times'][-1]==2887*170000,'whole')
    need(pre['frames']==ref['frames'][:len(pre['frames'])] and pre['frames'][-1][1:5]==[2012,-1205,91,-25],'6b')
    pay=lambda t:ref['frames'][ref['times'].index(t*170000)]
    control={str(t):pay(t)for t in (992,993,1119,1159,1220,1257,1297,1338,1358,1398)}
    need([pay(1398)[0],'room','7']in ref['events']and
      [round(pay(t)[1])for t in (993,1119,1220,1257)]==[1668,2005,2164,2328] and
      [-round(pay(t)[2])for t in (992,993,1119,1220,1358)]==[1125,1123,1205,1308,1371],'sites')
    first=pre['frames'][-1][0]+43
    rail=z[7]['tracked']['Celeste.ZipMover@6b#2']
    sample=[[k-first,x-2096]for k,x,y in rail if 0<=k-first<=15 and y==-1152]
    need(sample==[[i,w]for i,w in enumerate([0]*10+[1,1,2,3,4,6])],'rounded calendar')
    t=programClockF()
    signal=[]
    for i,p in enumerate(z[:8]):
        q=z[i+8]
        need(p['frames']==q['frames'][:-1] and p['frames']==z[7]['frames'][:len(p['frames'])],'prefix')
        a=p['frames'][-1];b=q['frames'][-1]
        need(a[0]==first+8+i and a[3]==90 and a[2]==-1152 and b[4]==-105,'arc')
        cur,last=[p['player'][u][0]for u in ('currentLiftSpeed','lastLiftSpeed')]
        need(max(cur,last)<t['rate'][i]and abs(130+last-b[3])<.0001,'live lift')
        signal.append([i+8,a[0],a[1],cur,last,b[3]])
    need(signal[2][3]>26 and signal[3][3]==0 and signal[2][-1]==signal[3][-1] and signal[4][-1]>176,'zero carry')
    around=[u for u in z[7]['frames'] if abs(u[0]-first)<=1]
    need([i[7]for i in around]==[0,0,1]and around[1][2]==-1152,'timing')
    return dict(whole=control,elapsed=[126,98,101],row8=start[-1],branch=positions[-1],near=around,age=sample,
          movement=signal,sim=sh(g.EXE),start=sh(g.START),movie=digestH(('\n'.join(film)+'\n').encode()))
def deleteF():
    k='east0b';n,m,s,g,raw,ask,mask=piecesF(k)
    a=keepData(k+'.dat','read')
    first=next(rowsF(a));x=np.frombuffer(first[4:],dtype='u1').reshape(-1,32)
    z=x[:,0].astype(np.int64)+256*x[:,1].astype(np.int64)+65536*x[:,2].astype(np.int64)
    _,ids,f=np.unique(z,return_index=True,return_counts=True)
    p=int(ids[f==1][0])
    head=struct.pack('<I',len(z)-1)
    b=head+x[:p].tobytes()+x[p+1:].tobytes()+a[len(first):]
    need(sum(len(u)for u in rowsF(b))==len(a)-32,'erase only one')
    return (n,m,s,g,raw,ask,mask,b),dict(cut=66,serial=p,cell=int(z[p]),raw=digestH(a),missing=digestH(b))
def brokenF(k,act):
    path=RH/(k+'.reject.json')
    if k=='packet':
        (n,m,s,g,raw,ask,mask,w),value=deleteF()
        args=['warrant','-','mask']
        files={'grid.origin':raw,'grid.ask':ask,'mask':mask,'warrant':w}
    else:
        need(k=='slip','control')
        n,m,s,g,label,data=receiptAllF('silent')
        # Change only the support test, not zero velocity or sources.
        s=chan.inject(s,'if(!rock(x+i*d,y+1)&&!lip(x+i*d,y)){a.drop[k]=i;break;}',
                      'if(!rock(x+i*d,y+1))a.drop[k]=i;')
        args=['-','-'];files={label:data}
        value=dict(restore='allow free slip on a platform; no true absence of support')
    value.update(model=digestH(s.encode()),sources={a:digestH(v)for a,v in files.items()})
    if act=='read':
        v=read(path)
        value.update(code=v['code'],reason=v['reason'])
    else:
        with tempfile.TemporaryDirectory(dir=FT)as a:
            d=Path(a);q=d/'grid';q.write_bytes(g.encode())
            for name,v in files.items():(d/name).write_bytes(v)
            ex=chan.hall.compile(d,s)
            try:wsl(ex,q,str(n),str(m),'0',*[d/v if v!='-'else'-'for v in args],timeout=500)
            except subprocess.CalledProcessError as err:
                value.update(code=err.returncode,reason=err.stderr.strip())
                print(k,err.returncode,err.stderr[:103],flush=True)
            else:raise AssertionError('broken record accepted '+k)
    need(value['code']==5 and re.fullmatch(r'failed clearance [0-9]+ '+('1'if k=='packet'else'0')+r' [0-9]+',value['reason']),'rejection mode')
    keep(path,value,act=='write'and not path.exists())
    return value
if __name__=='__main__':
    for k in sys.argv[1:]:
        if k=='positive':print(digestControlF()['movement'])
        else:brokenF(k,'write')
~~~~~~

<a id="src-fcore-py"></a>
## fcore.py

[回到本节](README.md)

~~~~~~python
from fdive import *
def lensCore(f,opts,arcs,k,x,y):
    def profile(s,r):
        p=firstF(fallF(s,opts),k)
        p=supplyF(publishF(p,r,y),x)
        if arcs:p=curveF(p,r)
        return p
    return FunctionType(f.__code__,dict(f.__globals__,closedF=profile),'profile')
def coreF(txt):
    form,extra=txt.split('~')
    x,y,opts,k,v=map(int,extra.split('.'))
    return lensCore(rootF,opts,v,k,x,y)(form)
def gapF(txt):
    b,m,call=txt.split('/')
    def filter(s,r,band):
        s=fallF(s,int(b))
        p=fseal(s,r,band)
        if int(m):p=curveF(p,r)
        return p
    multiF(call,witnessF,seal=filter)
if __name__=='__main__':
    for v in sys.argv[1:]:
        if '~'in v:coreF(v)
        else:gapF(v)
~~~~~~

<a id="src-fcourse-py"></a>
## fcourse.py

[回到本节](README.md)

~~~~~~python
"""Project a payment onto a *real* aperture; do not use the overflight point."""
from fspot import *
from qrelay import tariffQ
def lanesF(s,v=0,init=6):
    # On K (not a real room change) the initial reserve is broad.
    if '// directedL'in s:
        s=mx.overlay(s,[
            ('if(ph==1&&day<=28)key|=K(bool(a.wr[0]||a.wl[0]))<<57;', 'if(ph==1&&day<=28)key|=K(bool(a.wr[0]||a.wl[0]))<<61;'),
            ('if(grace&&(q==F||q==R))break;',f'if((day>{init}?grace:a.ground)&&(q==F||q==R))break;'),
            ('if(!cell.in[1]&&!grace)for','if(!cell.in[1]&&!(day>'+str(init)+'?grace:a.ground))for')])
    if v&1:
        tables=''.join('{'+','.join(map(str,a))+'},' for a in tariffQ(0))
        s=chan.inject(s, '    if(y>120||day<105)return;',r'''    if(y>120||day<105)return;
    const int t=day,h=1248-y,u=max(2012,1600+x);
    constexpr int bill[][5]={LIST};
    int xx=0;
    for(auto& a:bill)if(t>=a[0]&&h>=a[1]&&h<=a[2]&&u<=a[3])xx=max(xx,a[4]);
    if(!xx||int(a.l)+XS*(xx+1)<0)return;'''.replace('LIST',tables))
    if v&2:
        s=chan.inject(s,'if(n<0)w.u=cl(w.u,0);','''if(n<0)w.u=cl(w.u,0);
        if((n<0&&a.d<0)||(n>0&&a.u<0))continue;''')
    if v&4:
        s=chan.inject(s,'    key|=K(inlet)<<63;','''    if(x>=198&&channel>1720){
        key|=K(min(62,(channel-1720)/174+1))<<42;
        key|=K(bool(a.half||a.jump))<<37;
        key|=K(bool(a.wr[0]))<<32;
        if(x<=262)key|=K(a.clk>=9)<<49;
    }
    key|=K(inlet)<<63;''')
    return s
def rollF(n,t,m,v,l):
    n,m,s,b=lampF(n,t,m,v)
    return n,m,lanesF(s,int(l)),b
if __name__=='__main__':
    for spec in sys.argv[1:]:multiF(spec,rollF,seal=fseal)
~~~~~~

<a id="src-fcrown-py"></a>
## fcrown.py

[回到本节](README.md)

~~~~~~python
"""Closed K proof, no imports from unsaved origin *states*. Ribbons are
untrusted proposed cuts. Scalar replay from K/certified cut(s) is decisive."""
from fports import *
from fshuttle import buyF
from fwater import captureF
import io,struct,hashlib
CR=FS/'passage'
CR.mkdir(exist_ok=True)
# a..b days, source discharge, outgoing tape, input-clock stride,
# publication stride, texture, customer. Legacy panels lack the day 0 slot.
BOOK={
'panel6b':(0,116,'','',6,6,0,''),
'coin0b': (66,114,'panel6b','panel6b',6,6,0,'t'),
'coin1b': (66,114,'panel6b','coin0b',6,6,1,'t'),
'coin2b': (66,114,'panel6b','coin1b',6,6,3,'ta'),
'bell0b': (66,114,'panel6b','coin2b',6,2,1,'ta'),
'bell1b': (66,114,'panel6b','bell0b',2,1,6,'ta'),
'bell2b': (66,114,'panel6b','bell1b',1,1,7,'ta'),
'arch0b': (54,66,'panel6b','panel6b',6,2,0,'bell1b'),
'arch1b': (54,66,'panel6b','arch0b',2,1,8,'bell2b'),
'tower1b':(54,114,'panel6b','tower',1,1,15,'ta'),
'base0b': (0,54,'','panel6b',6,2,1,'tower1b'),
'base1b': (0,54,'','base0b',2,1,2,'tower1b'),
'wing0b': (0,66,'','bundle',1,2,2,'bell2b'),
'east0b': (66,114,'wing0b','bell2b',1,1,7,'ta')}
MOSAIC={'tower':['arch1b','bell2b'],'bundle':['base1b','tower1b']}
OUTS={'panel6b':[('ground.cut.'+str(i),f'panel6b-cut-{i}')for i in (54,66)],
      'wing0b':[('ground.outgoing','wing0b.ammo')],
      'east0b':[('ground.port','east0b.port')]}
LEGACY=set(('panel6b','coin0b','coin1b'))
def keepData(name,act):
    p=CR/(name+'.gz')
    if act=='write'and not p.exists():
        src=FT/name
        need(src.exists()and src.stat().st_size>0,'absent '+name)
        tmp=p.with_suffix('.part')
        with open(src,'rb')as f,open(tmp,'wb')as h:
            with gzip.GzipFile(filename='',mode='wb',fileobj=h,compresslevel=2,mtime=0)as z:
                while chunk:=f.read(1<<20):z.write(chunk)
        tmp.replace(p)
    v=gzip.decompress(p.read_bytes())
    if act=='write':need(digestH(v)==sh(FT/name),'modified '+name)
    return v
def rowsF(raw):
    p=0
    while p<len(raw):
        n=struct.unpack_from('<I',raw,p)[0];until=p+4+n*32
        need(until<=len(raw)and n<30000000,'ribbon')
        yield memoryview(raw)[p:until]
        p=until
    need(p==len(raw),'eof')
def tableF(n):
    a,b,_,_,_,stride,_,_=BOOK[n]
    y=keepData(n+'.dat','read')
    raw=list(rowsF(y))
    need(len(raw)==b-a+int(n not in LEGACY)and len(raw[-1])==4,'final page '+n)
    first=a+int(n in LEGACY)
    cells=dict(zip(range(first,b+1),raw))
    need(all((t-a)%stride==0 or len(p)==4 for t,p in cells.items()),'private date')
    return cells
def stitchF(k,z,n,s):
    if not k:return b''
    tags=MOSAIC.get(k,[k]);pages={}
    for j in tags:
        a,b,*_=BOOK[j]
        need(BOOK[j][5]==s and (a-z)%s==0,'clock')
        for t,p in tableF(j).items():
            if t<b:
                need(t not in pages,'overlap')
                pages[t]=p
    need(all(t in pages for t in range(z+1,n)),'coverage')
    return b''.join(pages[t]for t in range(z+1,n))+bytes(4)
def termsC(s,src):
    arr=[]
    for k,lo,hi,discount in bandsF(src+'-0-0'):
        raw=gzip.decompress((FS/(k+'.demand.gz')).read_bytes())
        need(digestH(raw)==read(FS/(k+'-rates.json'))['sketch'],'ticket')
        # Isolate postF from the working copy.
        with tempfile.TemporaryDirectory(dir=FT)as v:
            p=Path(v);(p/(k+'.demand')).write_bytes(raw)
            f=postF([(k,lo,hi,discount)],p)
        if len(f):arr.append(f)
    orders=np.unique(np.concatenate(arr))
    return matchF(s,len(orders),0,105 if src=='ta'else 110),orders.tobytes()
def piecesF(k):
    z,n,base,prev,w,d,id0,q0=BOOK[k]
    if k=='panel6b':
        name,n,m,s,g,*_=editorF['keysC']('panel6b:116_2_64:61:',fanF,True,fseal)
        s=captureF(s,(48,54,66,78))
        return n,m,s,g,b'',b'',b''
    origin=b''
    if z:
        origin=keepData(base+('.ammo'if base=='wing0b'else '-cut-'+str(z)),'read')
        need(len(origin)>0 and len(origin)%56==0,'ledger')
        class Supply:
            def stat(self):
                self.st_size=len(origin)
                return self
        zone=FunctionType(stageF.__code__,dict(stageF.__globals__,startFile=lambda q:Supply()),'zone')
        u=id0 if k.startswith('coin') else 0
        steps,m,s,g=zone(n,z,0,u)
    else:
        u=id0 if k.startswith('base')else 0
        steps,m,s,g=primaryF(n,z,u,0)
    need(steps==n-z,'clock')
    if q0 in ('t','ta'):
        s,ask=termsC(s,q0)
    else:
        need(BOOK[q0][0]==n and q0 not in LEGACY and z<n<105,'cut request')
        s=wallF(s,n,114)
        ask=bytes(tableF(q0)[n])
        need(len(ask)>4,'target')
    s=fseal(s,True,61)
    if k not in LEGACY:
        if k=='wing0b':
            s=lens_wrapF(3,2,1,w,d)(s,True)
        else:
            if not k.startswith(('base','coin')):s=shapeF(s,id0)
            s=supplyF(publishF(s,True,d),w)
        if q0 not in ('t','ta'):
            s=chan.inject(s,'AtlasL inL,warrant;', 'AtlasL inL,warrant,nextF;')
            if k=='wing0b':s=receiptF(s,True)
        if k=='east0b':
            s=registerF(termsF(zeroF(s,7),True,6,True),True)
    mask=stitchF(prev,z,n,w)
    return steps,m,s,g,origin,ask,mask
def issuedF(k,act):
    source=keepData(k+'.dat',act)
    report=keepData(k+'.chk',act)
    n,m,s,g,raw,ask,mask=piecesF(k)
    supplied=OUTS.get(k,[])
    names={x:digestH(keepData(x,act)) for _,x in supplied}
    sp=CR/(k+'.cc')
    depositH(sp,s.encode(),act=='write'and not sp.exists())
    rows=report.decode().splitlines()
    time0=BOOK[k][0]
    fields=rows[-1].split()
    need(fields[::2]==['Cleared','red','tainted','support','terminal'],'tag')
    arcs,red,tainted,support,terminal=map(int,fields[1::2])
    cm=list(rowsF(source));need(4*len(cm)+32*support==len(source),'row tally')
    need(len(tableF(k))==len(cm),'stamp')
    cash=rows[:-1]
    if raw:
        need(cash.pop(0).split()==['Initial',str(time0),str(len(raw)//56)],'checked cut')
    else:need(int(cash[0].split()[1])==245*75,'K')
    need(len(cash)==n and all(int(w.split()[0])==t+1 for t,w in enumerate(cash)),'days')
    if k=='wing0b':need(len(keepData(k+'.ammo','read'))==terminal*56,'ship')
    if k=='east0b':need(len(keepData(k+'.port','read'))==terminal*64,'release')
    if act in ('write','check'):
        tick=time.monotonic()
        with tempfile.TemporaryDirectory(dir=FT)as a:
            d=Path(a);p=d/'ground';p.write_bytes(g.encode())
            if raw:(d/'ground.origin').write_bytes(raw)
            if ask:(d/'ground.ask').write_bytes(ask)
            if mask:(d/'mask').write_bytes(mask)
            (d/'warrant').write_bytes(source)
            try:
                binary=chan.hall.compile(d,s)
                log=wsl('/usr/bin/prlimit','--as=12400000000','--',binary,p,str(n),str(m),'0',
                        d/'warrant','-',d/'mask'if mask else '-',timeout=566)
                if log.encode()!=report:
                    rej=FT/f'{k}-pair-{time.time_ns()}.log';rej.write_bytes(log.encode())
                    print(rej.name, next((a[:65],b[:65])for a,b in zip(log.splitlines(),report.decode().splitlines())if a!=b),flush=True)
                    raise AssertionError('reconstruction')
                for target,name in supplied:need(sh(d/target)==names[name],'successor '+name)
            except (subprocess.TimeoutExpired,subprocess.CalledProcessError)as exc:
                note=FT/f'{k}-pair-{time.time_ns()}.log';note.write_text(f'{exc}\n{exc.stdout}\n{exc.stderr}',encoding='utf8')
                print(note.name,str(exc.stderr)[:520],str(exc.stdout)[-125:],flush=True);raise
        print(k,round(time.monotonic()-tick,1),arcs,support,terminal,flush=True)
    r=dict(rule=list(BOOK[k]),compiler=sh(sp),grid=digestH(g.encode()),warrant=digestH(source),
       raw=digestH(raw),ask=digestH(ask),mask=digestH(mask),rows=len(source),outputs=names,result=digestH(report),
       arcs=arcs,red=red,tainted=tainted,support=support,terminal=terminal)
    keep(CR/(k+'.json'),r,act=='write'and not(CR/(k+'.json')).exists())
    return r
def untilF(kind,keys):
    return {k:issuedF(k,kind)for k in keys}
if __name__=='__main__':
    mode=sys.argv[1]
    need(mode in ('write','read','check'),'mode')
    bill=untilF(mode,sys.argv[2:]or BOOK.keys())
    print('passage',len(bill),sum(q['arcs']for q in bill.values()))
~~~~~~

<a id="src-fcurve-py"></a>
## fcurve.py

[回到本节](README.md)

~~~~~~python
"""Geometric dual variables: preserve the X residue cost of a sustained fast
heading while only exporting 48-byte *upper* projections at the cuts."""
from fcoal import *
import warc
def curveF(s,review=False):
    # Same pullbacks as Windlass. The outward charge for grants on the next
    # frame is explicit in the present controller (separate refund/retention).
    inc=(warc.WI/'arc.hpp').read_text(encoding='ascii')
    mods=[
        ('    void vx(int n){r=n;l=-n;}',inc+'    void vx(int n){r=n;l=-n;unitX(n);}'),
        ('void fresh(int n){r=l=n;}','void fresh(int n){r=l=n;unitX(n);}'),
        ('void reverse(int n){r=', 'void reverse(int n){optionX(n);r='),
        ('void zeroX(){ax=bx=Q/2;}', 'void zeroX(){ax=bx=Q/2;resetX();}'),
        ('void freeX(){ax=bx=Q;}', 'void freeX(){ax=bx=Q;resetX();}'),
        ('sizeof(Sky)==48&&','sizeof(Sky)==64&&offsetof(Sky,m)==48&&'),
        ('val=max(val,w[0]);','if(s==1){b.optionX(w[0]);}val=max(val,w[0]);'),
        ('b.r=max<int>(b.r,130*XS);','b.optionX(130*XS);b.r=max<int>(b.r,130*XS);'),
        ('s.r=mul(s.r);','s.amplifyX();s.r=mul(s.r);'),
        ('swept(j,y,q,b);','b.advanceX(a,d);swept(j,y,q,b);'),
        ('void pose(int x,int f,int q,Sky a){','void pose(int x,int f,int q,Sky a){\n    a.boundX();'),
        ('b.r=friction(a.r,a.ground);','b.r=friction(a.r,a.ground);b.brakeX();'),
        ('z.r=add(b.r,240);','z.r=add(b.r,240);z.shiftX(241);'),
        ('a.r=679;a.l=-678;', 'a.unitX(679);a.r=679;a.l=-678;'),
        ('if(sign>0){h.r=upper;', '''if(sign>0){
                    if(lower==1221){h.optionX(1019);h.amplifyX();}
                    else h.optionX(lower==1440?1440:1019);
                    h.r=upper;'''),
        ('sizeof(Spot)==64','sizeof(Spot)==80'),
        ('in.read((char*)&a,48);','in.read((char*)&a,48);a.resetX();'),
        ('static_assert(sizeof(Offer)==64);','static_assert(sizeof(Offer)==80&&offsetof(Offer,a)==16);'),
        ('Offer p;int i=0;', 'Offer p{};int i=0;'),
        ('f.read((char*)&p,sizeof p)','f.read((char*)&p,64)'),
        ('array<uint64_t,6>>(v)==bit_cast<array<uint64_t,6>>','array<uint64_t,8>>(v)==bit_cast<array<uint64_t,8>>')]
    used=[p for i,p in enumerate(mods)if not ((i==16 and 'in.read((char*)&a,48);'not in s) or (17<=i<=19 and 'struct Offer{'not in s))]
    s=mx.overlay(s,used)
    need(s.count('z.r=add(z.r,240);')==2,'taps')
    s=s.replace('z.r=add(z.r,240);','z.r=add(z.r,240);z.shiftX(241);')
    if review:
        s=mx.overlay(s,[
          ('using I=array<int16_t,48/2>;using U=array<uint8_t,48>;', 'using I=array<int16_t,64/2>;using U=array<uint8_t,64>;'),
          ('for(unsigned j=32;j!=x.size();++j)x[j]=max(x[j],y[j]);','''for(unsigned j=32;j!=48;++j)x[j]=max(x[j],y[j]);
        for(int i=0;i<8;i++){
            int j=48+2*i;
            const int value=max(int(m[i]),int(p.m[i]));
            x[j]=value;x[j+1]=value>>8;
        }''')])
        s=s.replace('array<int16_t,24>>','array<int16_t,32>>').replace('array<uint8_t,48>>','array<uint8_t,64>>')
    else:
        need(s.count('__m128i a,b,c;')==2,'shape')
        s=s.replace('__m128i a,b,c;','__m128i a,b,c,d;')
        s=mx.overlay(s,[('_mm_max_epu8(v.c,w.c)', '_mm_max_epu8(v.c,w.c),_mm_max_epu16(v.d,w.d)'),
            ('_mm_min_epu8(v.c,w.c)', '_mm_min_epu8(v.c,w.c),v.d')])
    return s
def archCurveF(call):
    def profile(s,r,gap):
        return curveF(publishF(s,r,gap),r)
    return FunctionType(forgeF.__code__,dict(forgeF.__globals__,publishF=profile),'curved')(call)
if __name__=='__main__':
    for k in sys.argv[1:]:archCurveF(k)
~~~~~~

<a id="src-fdive-py"></a>
## fdive.py

[回到本节](README.md)

~~~~~~python
"""Distinguish the spike-board snap from an actual fast fall."""
from fcheckpt import *
def fallF(s,b):
    c=chan.inject
    if b&1:
        s=c(s,'        a.fresh(HI);a.grace=5;',r'''        a.fresh(HI);a.grace=5;if(y==129)a.by=2;''')
    if b&2:
        s=c(s,'    if((q==F||a.extra||q==R)&&!a.ground&&at(x,f).snap){',r'''    if((q==F||q==R||((q==N||q==C)&&a.extra))&&!a.ground&&at(x,f).snap){
        if(q==N||q==C){
            a.d=cl(a.d,106*YS);
            if(a.d+a.u<0)return;
        }''')
    if b&4:
        s=c(s,'        a.mark=0;\n        src->put(address(x,y,N,', '''        a.extra=7;
        a.mark=0;
        src->put(address(x,y,N,''')
        s=c(s,'        a.clk=0;a.vy(0);','        a.extra=18;a.clk=0;a.vy(0);')
    if b&8:
        # HYPOTHESIS to test importance of clearing old timers; not a proved restriction.
        s=c(s,'        a.u=0;a.d=240*YS;', '''        a.u=0;a.d=240*YS;
        a.nojump();a.refund=0;a.hop=0;''')
    if b&16:
        # Diagnostic ceiling, not used for proof.
        s=c(s,'        a.u=0;a.d=240*YS;', '        a.u=0;a.d=190*YS;')
    if b&32:
        s=c(s,'        a.mark=0;\n        src->put(address(x,y,N,','''        a.fresh(170*XS);a.zap();
        a.mark=0;
        src->put(address(x,y,N,''')
    return s
def firstCostF(n,g,sty,key,act,b):
    n,m,s,z=witnessF(n,g,sty,key,act);return n,m,fallF(s,int(b)),z
def diveF(arg):
    v,t=arg.split('/')
    return multiF(t,lambda *d:firstCostF(*d,v),seal=fseal)
if __name__=='__main__':
    for v in sys.argv[1:]:
        n,t=v.split('/',1)
        multiF(t,lambda *args:firstCostF(*args,n),seal=fseal)
~~~~~~

<a id="src-fdock-py"></a>
## fdock.py

[回到本节](README.md)

~~~~~~python
"""Cover interfaces on cuts. The horizon used by the child must be no
later than the parent's, and the price predicate no broader."""
from fstrata import *
from types import FunctionType
class WindowF:
    def __init__(self,base):
        self.base=base
        self.start=lambda z:FT/f'{base}-cut-{z}'
        def local(f,**kw):return FunctionType(f.__code__,dict(f.__globals__,startFile=self.start,**kw),f.__name__,f.__defaults__)
        self.header=local(stageF)
        self.run=local(strataF,stageF=self.header)
        self.ceiling={'note4b':112,'panel6b':116}[base]
    def execute(self,spec,mod=None):
        name,argv,prev=spec.lstrip('!').split(':')
        n,z,v,w=map(int,argv.split('_'))
        need(n<=self.ceiling and n>z and z in (slicesF if self.base=='note4b'else (48,54,66,78)), 'child')
        return self.run(spec.lstrip('!'),spec.startswith('!'),mod)
def fareF(s,kind):
    # Optional obligation at the TRUE exit. Windows of interest are unions.
    p='    if(!xx||int(a.l)+XS*(xx+1)<0)return;'
    if not kind or kind=='all':return s
    args=kind.split('.')
    if args[0]=='lo':
        u,r,e=map(int,args[1:])
        test=f'if(t>={u} && (a.r+XS<={r}*XS||t>={e}))return;'
    elif args[0]=='roof':
        u,g=map(int,args[1:]);test=f'if(t>={u}||h<{g})return;'
    elif args[0]=='part':
        a,b=map(int,args[1:]);test=f'if(h<{a}||h>{b})return;'
    elif args[0]=='fast':
        r=int(args[1]);test=f'if(a.r+XS<={r}*XS)return;'
    else:raise ValueError(args)
    return chan.inject(s,p,p+'\n    '+test)
def coldF(task):
    base,kind,spec=task.split('/',2)
    return WindowF(base).execute(spec,lambda s:fareF(s,kind))
if __name__=='__main__':
    for v in sys.argv[1:]:coldF(v)
~~~~~~

<a id="src-fdoors-py"></a>
## fdoors.py

[回到本节](README.md)

~~~~~~python
"""Static first experiments -- source authenticated from the previous weighted envelope."""
from fopen import *
import qrobust as rb, qmarket as mk,gzip
def paperF():
    k=cert('quarry6')['ledger']['cover']
    b=gzip.decompress((mk.QS/'cover.bin.gz').read_bytes())
    need(q.digestH(b)==k['all'],'arrival paper')
    return b
def makeF(s,t):
    if t&1:
        s=eastF(s,t)
        s=chan.inject(s,'b.hop=1;b.either();if(h>1205)','b.hop=2;b.either();if(h>1205)')
        s=chan.inject(s,'b.refund&&(day==1||b.refund!=12)','b.refund&&(day<=24||b.refund!=12)')
    elif t&2:s=safeW(tiltL(s))
    return s
def openB(tag):
    k,n,flags,sty,t=tag.split('_')
    m=int(flags)
    n1,m,s,geo,send=rb.openQ(f'{k}_{n}_{m}_{sty}_0',paperF())
    s=makeF(s,int(t))
    return n1,m,s,geo,send
def frameF(spec,fn=openB):
    label,job=spec.split(':')
    n,m,s,g,send=fn(job)
    return q.trialsH(label,n,m,s,folder=FT,footprint=g,extra=send,hist=label.endswith('h'),timeout=511)
if __name__=='__main__':
    for u in sys.argv[1:]:frameF(u)
~~~~~~

<a id="src-fdraw-py"></a>
## fdraw.py

[回到本节](README.md)

~~~~~~python
"""H influences V? Build the actual changing horizontal collision surface.
No V motion until the target itself. Time h = first H rider at P_h, so
for j=11 in the control loop the S_(h+10) displacement has just happened."""
from fhand import *
def wetF(h,mode=0,time=132):
    n,m,s,g=recordHandF(h)
    n=time-h
    need(117<=h<=120 and 11<=n<=15,'movers')
    c=chan.inject
    s=c(s,'bool rock(int x,int y,int h=0){',r'''int dtH=0;
constexpr int rampH[]={0,0,0,0,0,0,0,0,0,0,0,1,1,2,3,4};
constexpr int paidH[]={0,0,0,0,0,0,0,0,0,11,24,38,51,64,76,89};
int slideH=0;
bool rock(int x,int y,int h=0){''')
    s=c(s,'    int h0=h?11:6;', '''    int h0=h?11:6;
    if(x>132+slideH&&x<172+slideH&&y>240&&y<256+h0)return true;''')
    anchor='    for(bool b:{false,true})for(int y=0;y<=H;y++)for(int x=4;x<W-3;x++){'
    s=c(s,anchor,'''    for(int i=20;i<=23;i++)for(int j=33;j<=34;j++){
        req(solid[j][i],"original H");solid[j][i]=false;
    }
    for(auto &pl:rooms)for(auto &row:pl)for(auto &b:row)b=Meta{};
'''+anchor)
    s=c(s,'    for(day=1;day<=stopAt;day++){',r'''    for(day=1;day<=stopAt;day++){
        dtH=rampH[day]-slideH;
        req(dtH>=0&&dtH<=1,"step");
        if(dtH){
            slideH=rampH[day];ifstream f2(argv[1]);make_board(f2);
        }''')
    # Influence early enough: debit actual H X lift upper at the largest
    # possible coefficient (1.25); P9 even though S8 moves by zero.
    s=between(s,'    if(day>=9){','    if(min(f,zone)>',r'''    if(q==F||q==N||q==C){
        const int inc=paidH[day]*XS;
        a.r=a.r>=HI-inc?HI:a.r+inc;
    }
''')
    s=c(s,'void bank(int x,int y,int q,Sky b){',
        'void sales(int x,int y,int q,Sky b,bool floorH,bool thornH){')
    s=c(s,'if(!t.floor||a.d<0||t.poison)continue;', 'if(!floorH||a.d<0||thornH)continue;')
    s=c(s,'if(!t.poison&&b.clk>=6)a.charged=1;', 'if(!thornH&&b.clk>=6)a.charged=1;')
    s=c(s,'if(t.floor&&a.u<=0)continue;', 'if(floorH&&a.u<=0)continue;')
    s=c(s,'void drive(){',r'''void bank(int x,int y,int q,Sky b){
    use(b);
    // The only integer perturbation before P is the displacement
    // at S and an optional echo through the ClimbHop pointer.
    const bool near=dtH&&(x>=129&&x<=179&&y>=237&&y<=268);
    for(int ad=0;ad<=(near?dtH:0);++ad)
    for(int dn=0;dn<=(near?2:0);++dn){
        int z=x+ad,r=y+dn;
        auto &f=at(z,r);if(f.in[0])continue;
        Sky c=b;
        if(near){c.freeY();c.freeX();}
        if(f.in[1])c.leg=0;
        if(!c.i1&&!c.leg)continue;
        for(int echo=0;echo<=dtH;echo++){
            int v=z+echo;auto &b2=at(v,r);
            if(b2.in[0])continue;
            Sky w=c;
            if(dtH)w.freeX();
            if(b2.in[1])w.leg=0;
            if(!w.i1&&!w.leg)continue;
            sales(v,r,q,w,f.floor,f.poison);
        }
    }
}
void drive(){''')
    s=c(s, '    hand(argv[1]);','')
    # From P_t to P_f, free a double 1.201, +41 jump and +90 lift on EVERY
    # read, plus ALL floor/side nudges, and up to two copies of the H step.
    s=c(s, '    if(!permitted(x,y,q,a))return;',r'''    {
        int n=stopAt-day;
        if(n==0)return;
        if(n<=6){
            int w=max({325*XS,int(a.r),int(a.wr[0])});
            if(w<HI&&(252-x-9*n)*35900LL>(w+6*132*n)*148LL*n)return;
        }
    }
    if(!permitted(x,y,q,a))return;''')
    if mode&1:
        # Every real horizontal lift application in this chamber occurs
        # on a new jump, an F0 or a Climb release with zero X.
        s=c(s,'    if(q==F||q==N||q==C){','    if(q==F||q==C||(q==N&&(a.jump==11||a.half==11||a.high==14||a.r<=170*XS))){')
    if mode&2:
        # Horizontal echoes require a ClimbUpdate (no swim).
        s=mx.overlay(s,[
            ('if(day<=6)key|=K(inlet)<<63;', 'key|=K(inlet||q==C)<<63;'),
            ('echo<=dtH;','echo<=dtH*inlet;'),
            ('if(dtH)w.freeX();','if(dtH&&inlet)w.freeX();')])
    if mode&4:
        # The leftmost deck protrusions are at x=132. There is no H
        # unquantized speed before action nine.
        s=c(s,'    if(q==F||q==C', '    if((day>=11 || x<=177) && (q==F||q==C')
        s=c(s,'a.r<=170*XS))){','a.r<=170*XS)))){')
    return n,m,s,g
def runWetF(tag,job,task='write'):
    h,v,t=map(int,job.split('_'))
    n,m,s,g=wetF(h,v,t)
    def make(d): (d/'grid.riders').write_bytes((FT/'nailH.riders').read_bytes())
    data=FT/(tag+'.wet')
    if task!='read':
        tick=time.monotonic()
        with tempfile.TemporaryDirectory(dir=FT)as a:
            d=Path(a);p=d/'grid';p.write_bytes(g.encode());make(d)
            try:
                b=chan.hall.compile(d,s)
                res=wsl('/usr/bin/prlimit','--as=10500000000','--',b,p,str(n),str(m),'0','-','-',timeout=430)
            except (subprocess.TimeoutExpired,subprocess.CalledProcessError)as exc:
                note=FT/f'{tag}.{time.time_ns()}.note';note.write_text(f'{exc}\n{exc.stdout}\n{exc.stderr}',encoding='utf8')
                print(note.name,str(exc.stderr)[:430],str(exc.stdout)[-213:],flush=True);raise
        print(tag,round(time.monotonic()-tick,3),res.splitlines()[-1],flush=True)
        depositH(data,res.encode(),task=='write' and not data.exists())
    a=data.read_text().splitlines()
    need(a[-1].endswith('terminal 0')and len(a)==n+2,'full')
    return s,g,a
if __name__=='__main__':
    for z in sys.argv[1:]:runWetF(*z.split(':'))
~~~~~~

<a id="src-feast-py"></a>
## feast.py

[回到本节](README.md)

~~~~~~python
"""Test the western-clamp exception with independent probes."""
from fyear import *
from fclamp import op,clampF
def firstF(arg):
    text,h=arg.rsplit('.',1)
    k,m,s,g,e=priceF(text)
    need(text.startswith('E_'),'trigger')
    s=chan.inject(s,'census(9,g-1000);early(x,y,q,a);return;', '''census(9,g-1000);
            if(g>1266||q==F||a.wr[0]>LIMIT*XS||a.wl[0]>LIMIT*XS)early(x,y,q,a);
            return;'''.replace('LIMIT',str(int(h))))
    return k,m,s,g,e
def pastF(arg):
    n,w,k,m=map(int,arg.split('_'))
    s=op.guardP('AE',n,w,67,122+n).source
    s=chan.inject(s,'a.wr[0]>170*XS||a.wl[0]>170*XS','a.wr[0]>CAP*XS||a.wl[0]>CAP*XS'.replace('CAP',str(k)))
    if m:s=q.slopeV(safeW(tiltL(s)))
    return n,67,s,op.stoneP(),None
def probesF(arg):
    if arg[0]=='E':return firstF(arg)
    if arg[0]=='p':return pastF(arg[1:])
    return clampF(arg)
if __name__=='__main__':
    for spec in sys.argv[1:]:trailF(spec,probesF)
~~~~~~

<a id="src-ffare-py"></a>
## ffare.py

[回到本节](README.md)

~~~~~~python
from fnumber import *
FEES=(326,286,255)
def menuF():
    parent=priorF()
    b,p=graphF()
    old=b.duel(p)
    need(json.loads(json.dumps(old['proof']))==parent['monitor']['dfa']['proof'],'old monitor')
    before=(314,275,248)
    cases={}
    for mask in range(8):
        key=tuple(a if (mask>>i)&1 else c for i,(a,c)in enumerate(zip(FEES,before)))
        result=b.duel(proposeF(key))['proof']
        cases['/'.join(map(str,key))]=result['result']
    bill=b.duel(proposeF(FEES))
    q=bill['proof']
    need(list(b.check_turn(q))==q['stats']==[83,425,2,86]and q['result']==[722]*3 and
        q['term']==[[54,4],[78,-1]],'shortest frontier')
    need([z[0]for z in cases.values()]==[710,711,710,715,710,711,710,722],'overlap')
    return dict(dfa=bill,ablation=cases,targets=FEES)
def totalF(menu):
    u=priorF();p=u['bill']
    need(p['first6']==772 and p['toK']==157 and p['lower']==2521 and p['gap']==366 and
        p['after9']==[min(w)for w in u['arms']]==[882,950] and p['first9']==1639,'antecedent')
    t=tiersF()
    need(all(a>=326 and w>=286 and r>=255 for n,a,r,w in t.values()),'cuts')
    cost=menu['dfa']['proof']['result'][0];fst=p['first6']+p['toK']+cost
    delta=fst-p['first9'];east,west=[fst+n for n in p['after9']]
    fee=[[k,l,a+delta*int(k=='6'),b,c-delta*int(k=='6')]for k,l,a,b,c in u['official']]
    totals=[sum(v[i]for v in fee)for i in (2,3,4)]
    need([east,west,delta]==[2533,2601,12]and totals==[2533,2887,354]and west<cert('flintlock')['goal']==2886,'clock')
    r=ROOT/'fork1/race_resume/result.json';z=read(r)
    need(sh(r)==u['recorded']and [z[k]for k in ('map','side','slot','paid_game_ticks','native_ticks_100ns')]==
        ['Celeste/1-ForsakenCity','A',14,2887,2887*170000]and all(z[k]for k in ('recorded_from_start','valid','completed')),'upper')
    return dict(bill=dict(p,first9=fst,mid=p['toK']+cost,lower=east,ms=17*east,west=west,
        westMs=17*west,gap=354,fork=[fst+n for n in p['segment']]),
        official=fee,prior=p,arms=u['arms'],recorded=sh(r))
if __name__=='__main__':
    q=menuF();print(q['ablation'],totalF(q)['bill'])
~~~~~~

<a id="src-ffull-py"></a>
## ffull.py

[回到本节](README.md)

~~~~~~python
"""Do not conflate *possible* rides with actual rides. A loose H test
may fire at r while a real character aboard this cell first engages at r+1.
Sequence: all possible dates -> each dated population -> first V challenge.
The date-121 disjunction has a separate non-engagement clause."""
from fcrown import *
import ftill as ti
import foffer as fo
from ftill import mk
RH=FS/'motion'
RH.mkdir(exist_ok=True)
def allRidesF(s):
    s=fo.firstF(s)
    # Export, DO NOT terminate the path. This also lets later poses
    # inconsistent with an earlier actual activation reach the register.
    old='''        if(victory<0){victory=parent;finalKey=key;finalA=a;}
        return;
    }
    if(!permitted(x,y,q,a))return;'''
    return chan.inject(s,old,'''        // The real rider test need not have been true.
    }
    if(!permitted(x,y,q,a))return;''')
def receiptAllF(k):
    if k=='north':
        n,m,s,g,_=ti.wholesaleF(ti.WHOLESALE)
        return n,m,allRidesF(mk.redH(s)),g,'grid.arm',gzip.decompress((FS/'year.gz').read_bytes())
    if k in ('relay','silent'):
        who='H_120'if k=='relay'else'V_132'
        n,m,s,g,_=ti.stakesF('east0b+'+who+'_67_0_2_7+105+114+48+3+7')
        s=mk.redH(s)
        if k=='relay':s=allRidesF(s)
        with tempfile.TemporaryDirectory(dir=FT)as p:
            file=Path(p)/'clipped'
            file.write_bytes(keepData('east0b.port','read'))
            v=buyF('east0b',file)
        need(len(v)==158645 and min(v['t'])==105 and max(v['t'])==112,'input series')
        return n,m,s,g,'grid.arm',v.tobytes()
    if k=='tone':h=121;j=0
    elif k in ('vow','echo'):h=117;j=1 if k=='vow'else 2
    else:h=int(k[1:]);j=0;need(k in ('d118','d119','d120'),'spec')
    n,m,s,g=(ti.runColorF.__globals__['wetF'] if h==121 else ti.wetF)(h,j,132)
    source='north'if h==121 else'relay'
    return n,m,s,g,'grid.riders',gzip.decompress((RH/(source+'.visits.gz')).read_bytes())
LEFT=['relay','silent','north','vow','echo','d118','d119','d120','tone']
def stageAllF(k,act):
    need(k in LEFT and act in ('read','write','check'),'job')
    n,m,s,g,key,data=receiptAllF(k)
    rep=RH/(k+'.log');cc=RH/(k+'.cpp');vs=RH/(k+'.visits.gz')
    outlet=k in ('relay','north')
    def noOverwrite(file,by):depositH(file,by,act=='write'and not file.exists())
    if act!='read':
        t0=time.monotonic()
        with tempfile.TemporaryDirectory(dir=FT)as tmp:
            d=Path(tmp);p=d/'grid';p.write_bytes(g.encode());(d/key).write_bytes(data)
            try:
                binary=chan.hall.compile(d,s)
                res=wsl('/usr/bin/prlimit','--as=11000000000','--',binary,p,str(n),str(m),'0','-','-',timeout=566)
            except (subprocess.TimeoutExpired,subprocess.CalledProcessError)as exc:
                note=FT/f'{k}-whole-{time.time_ns()}.note';note.write_text(f'{exc}\n{exc.stdout}\n{exc.stderr}',encoding='utf8')
                print(note.name,str(exc.stderr)[:430],str(exc.stdout)[-220:],flush=True);raise
            if outlet:
                src=(d/'grid.riders').read_bytes()
                if act=='write'and not vs.exists():depositH(vs,gzip.compress(src,compresslevel=4,mtime=0),True)
                need(gzip.decompress(vs.read_bytes())==src,'all visits')
            noOverwrite(rep,res.encode())
        print(k,round(time.monotonic()-t0,2),res.splitlines()[-1],flush=True)
    noOverwrite(cc,s.encode())
    rows=rep.read_text().splitlines()
    tail=rows.pop().split()
    need(tail[::2]==['Cleared','red','tainted','support','terminal']and list(map(int,tail[3:8:2]))==[0]*3,'full')
    count=int(tail[-1]);paid=int(tail[1])
    fields=dict(grid=digestH(g.encode()),program=sh(cc),record=sh(rep),source=digestH(data),
                 n=n,m=m,edges=paid,outlets=count)
    if key=='grid.riders':
        h=132-n
        x=np.frombuffer(data,dtype=st.statetypeQ())
        real=len(x)if h==121 else int((x['t']==h).sum())
        need(rows.pop(0)==f'supply {real}'and real>0,'consume every matched record')
        fields['seats']=real
    if outlet:
        seats=gzip.decompress(vs.read_bytes())
        a=np.frombuffer(seats,dtype=st.statetypeQ())
        dates=[[int(t),int((a['t']==t).sum())]for t in sorted(set(a['t']))]
        need(count==len(a)>0 and min(a['t'])>=(117 if k=='relay'else 105) and
             max(a['t'])==105+n and min(a['x'])>=2092 and max(a['x'])<=2132,'ignition')
        fields.update(dates=dates,table=digestH(seats))
    else:need(not count,'all branches excluded')
    need(len(rows)==n and [int(q.split()[0])for q in rows]==list(range(1,n+1)),'horizon')
    keep(RH/(k+'.json'),fields,act=='write'and not(RH/(k+'.json')).exists())
    return fields
def wholeF(act,keys=LEFT):
    return {k:stageAllF(k,act)for k in keys}
if __name__=='__main__':wholeF(sys.argv[1],sys.argv[2:] or LEFT)
~~~~~~

<a id="src-fhand-py"></a>
## fhand.py

[回到本节](README.md)

~~~~~~python
"""H clock split at S_(h+10) immediately before its first integer movement.
A superscript absolute date is carried by the caller, not inserted as waiting."""
from foffer import *
FAMILY='east0b+H_120_67_0_2_7+105+114+48+3+7'
def recordHandF(t,free=0):
    n,m,s,g,_=stakesF(FAMILY)
    s=mk.redH(s)
    s=between(s,'void launch(){','#ifndef PROFILE',r'''void purchase(){req(false,"artificial wait");}
void launch(string path){
    ifstream file(path+".riders",ios::binary);req(file.good(),"source");
    int hdr[4];Sky a;unsigned cnt=0;
    while(file.read((char*)hdr,16)){
        file.read((char*)&a,48);req(file.good()&&hdr[0]>=117&&hdr[0]<=120,"header");
        if(hdr[0]!=HHH)continue;
        int x=hdr[1]-1960,y=1392-hdr[2],q=hdr[3];
        req(x>=132&&x<=172&&y>=240&&y<=266&&q>=0&&q<=L,"grid");
        src->put(address(x,y,q,a,0),a,0);cnt++;
    }
    req(file.eof()&&!file.gcount()&&cnt,"riders");
    cout<<"supply "<<cnt<<"\n";
}
void hand(string path){
    ofstream out(path+".reach",ios::binary);req(out.good(),"post");
    for(const auto &z:src->z){
        K k=z.id;int hdr[]={HHH,X(k)+1960,1392-Y(k),phase(k)};
        out.write((char*)hdr,16);out.write((char*)&z.a,48);
        req(out.good(),"publish");
    }
    out.close();req(out.good(),"all");
}
'''.replace('HHH',str(t)))
    s=mx.overlay(s,[
        ('    loadQ(argv[1]);',''),
        ('Tank u,v;src=&u;dst=&v;launch();','Tank u,v;src=&u;dst=&v;launch(argv[1]);'),
        ('    if(!support.empty()){','    hand(argv[1]);\n    if(!support.empty()){'),
        ('    if(hx){','    if(vx){'),
        ('void pose(int x,int f,int q,Sky a){',r'''void pose(int x,int f,int q,Sky a){
    // Unquantized lift can be observed: P9,P10. Even the old F0
    // velocity is enlarged before its substage merge.
    if(day>=9){
        int inc=(day==9?11:24)*XS;
        a.r=a.r>=HI-inc?HI:a.r+inc;
    }'''),
        ('if(g<=1210||g>=1296)return;', 'req(false,"far west");'),
        ('    if(y>311)return;','    if(y>311)return;')])
    return 10,m,s,g
def handF(h,act='write'):
    n,m,s,g=recordHandF(h)
    name='hatch'+str(h);path=FT/(name+'.reach');text=FT/(name+'.cert')
    if act!='read':
        tick=time.monotonic()
        with tempfile.TemporaryDirectory(dir=FT)as a:
            d=Path(a);p=d/'grid';p.write_bytes(g.encode());(d/'grid.riders').write_bytes((FT/'nailH.riders').read_bytes())
            try:
                b=chan.hall.compile(d,s)
                res=wsl(b,p,str(n),str(m),'0','-','-',timeout=444)
            except (subprocess.TimeoutExpired,subprocess.CalledProcessError)as exc:
                note=FT/f'{name}.{time.time_ns()}.note';note.write_text(f'{exc}\n{exc.stdout}\n{exc.stderr}',encoding='utf8')
                print(note.name,str(exc.stderr)[:430],str(exc.stdout)[-123:],flush=True);raise
            for v,tgt in [((d/'grid.reach').read_bytes(),path),(res.encode(),text)]:depositH(tgt,v,act=='write'and not tgt.exists())
        print(name,round(time.monotonic()-tick,3),res.splitlines()[-1],flush=True)
    data=np.fromfile(path,dtype=st.statetypeQ());raw=text.read_text().splitlines()
    need(len(raw)==12 and raw[-1].endswith('terminal 0') and len(data)==int(raw[10].split()[4])>0,'handoff')
    r=np.maximum(data['r'],data['ra'])/6
    print(h,len(r),int(max(data['x'])),int(max(r)),int(max(data['x']+r*(122-h)/60)),flush=True)
    return data
if __name__=='__main__':
    for h in sys.argv[1:]:handF(int(h))
~~~~~~

<a id="src-fharbor-py"></a>
## fharbor.py

[回到本节](README.md)

~~~~~~python
"""Price the first (not subsequent) exit at the western high gate."""
from fwest import *
from qprice import salaryQ,effectQ
def sharpenF(s,v):
    v=int(v)
    s=chan.inject(s,'if(n<0)w.u=cl(w.u,0);','''if(n<0)w.u=cl(w.u,0);
        if((n<0&&a.d<0)||(n>0&&a.u<0))continue;''')
    if v&1:s=safeW(tiltL(s))
    if v&2:
        s=mx.overlay(s,[
            ('if(!blank&&x==28&&s==-1&&y>32&&y<=66){','''if(!blank&&x==28&&s==-1&&y>32&&y<=66&&
            (a.extra||a.i2||q==L||q==B||q==R||q==S)){'''),
            ('if(!blank&&x<28&&f>=32&&f<=67){','''if(!blank&&x<28&&f>=32&&f<=67&&
            (s.attack||s.extra||s.i2||dash(q))){''')])
    if v&4:
        s=mx.overlay(s,[
            ('    if(day<=6)key','''    key|=K(a.grace)<<57;
    if(day<=6)key'''),
            ('if(a.ground&&(q==F||q==R))break;', 'if(grace&&(q==F||q==R))break;'),
            ('if(!cell.in[1]&&!a.ground)for(int k:', 'if(!cell.in[1]&&!grace)for(int k:'),
            ])
        s=chan.inject(s,'        blank=false;', '''        blank=false;
        req(!p.a.grace,"no grace across the door");''')
    if v&8:
        s=chan.inject(s,'    if(day<=6)key','''    if(x<79&&y<94){
        key|=K(a.i1+2*a.leg)<<55;
        key|=K(bool(a.extra||a.i2))<<48;
        key|=K(a.clk)<<38;
        key|=K(bool(a.jump||a.half))<<37;
        key|=K(min(31,max(0,int(a.l)-211)/90))<<42;
    }
    if(day<=6)key''')
    if v&16:
        s=chan.inject(s,'    if(day<=6)key','''    if(x>=140){
        key|=K(a.i1+2*a.leg)<<55;
        key|=K(a.clk)<<38;
        key|=K(bool(a.jump||a.half))<<37;
        key|=K(bool(a.attack))<<48;
        if(a.r>780)key|=K(min(31,1+(a.r-780)/120))<<42;
    }
    if(day<=6)key''')
    return s
def portF(arg):
    fam,k,z,v=arg.split('_')
    n,m,s,b,t=mk.billWQ('_'.join([fam,k,'0','2']))
    if int(z)&1:
        need(fam=='op','salary requires B')
        s=salaryQ(effectQ(s,153,147,1),360,1)
    return n,m,sharpenF(s,int(v)),b,t
def eastP(arg):
    fam,k,z,v=arg.split('_')
    if fam=='op':n,m,s,b,t=mk.slopeQ(f'op_{k}_0_360_1')
    else:n,m,s,b,t=mk.postQ(f'{fam}_{k}_0_29')
    return n,m,sharpenF(s,int(v)),b,t
if __name__=='__main__':
    for a in sys.argv[1:]:frameF(a,portF if a[0]=='w'else eastP)
~~~~~~

<a id="src-flattice-py"></a>
## flattice.py

[回到本节](README.md)

~~~~~~python
"""Project a few correlated bands only where the previous cuts leave
capacity. These bits are *not* state rewrites, and not equality tests.
The chronology and licensed signed envelopes are the constraints."""
from fattach import *
def bandageF(s,key):
    parts=[]
    if key&1:
        # Last turn downward. A short entry shot before or after the needle.
        parts.append('''    if(day<=31&&x<130&&y>=143&&y<=213){
        flags|=1+2+4;
        if(a.mark||channel>=450){
            key|=K(min(63,1+max(0,channel-480)/82))<<42;
            key|=K(a.ay/910)<<49;
            key|=K(a.refund>0)<<61;
            if(q==N)key|=K(a.clk)<<38;
        }
    }''')
    if key&2:
        parts.append('''    if(day<=47&&x>=77&&x<=139&&y>=169&&y<=210){
        flags|=1+2+4+8;
        if(a.u>0||a.grace||a.d>=2000||a.mark){
            if(channel>=650)key|=K(min(63,1+max(0,channel-660)/82))<<42;
            key|=K(max(a.half,a.jump))<<48;
            key|=K(a.ay/1540)<<52;
            key|=K(a.clk)<<38;
        }
    }''')
    if key&4:
        parts.append('''    if(day>=29&&x>=110&&x<194&&y<=194&&y>=111){
        flags|=1+2+8+16;
        if(a.high)key|=K(a.high)<<48;
        if(a.attack)key|=K(1)<<61;
        if(a.u>0){
            key|=K(a.ay/1201)<<52;
            key|=K(min(63,max(0,channel+59)/85))<<42;
            key|=K(a.leg+2*a.i1)<<55;
        }
    }''')
    if key&8:
        parts.append('''    if(x>=108&&x<=234&&y<=196&&day>=28){
        flags|=1+2+8+16;
        key|=K(min(63,max(0,channel+7)/87))<<42;
        key|=K(a.high)<<48;
        key|=K(a.leg+2*a.i1)<<55;
        if(y<=137)key|=K(a.ay/1201)<<52;
    }''')
    if key&16:
        parts.append('''    if(day<=24&&x<=116){
        flags|=1+2+4+8;
        if(y>=142)key|=K(a.refund)<<49;
        if(channel>=385){
            key|=K(a.hop)<<55;
            key|=K(min(63,1+max(0,channel-336)/72))<<42;
            if(y>=149)key|=K(a.ax/1201)<<53;
        }
    }''')
    if key&32:
        parts.append('''    if(x>=130&&x<=198&&y>=100&&y<=190){
        flags|=1+2+8+16;
        key|=K(a.high)<<48;
        key|=K(min(63,max(0,channel+11)/41))<<42;
        if(a.u>=0&&y<=148){
            key|=K(a.ay/720)<<52;
            key|=K(a.jump%4)<<55;
        }
    }''')
    return chan.inject(s,'    if((flags&1)||ph==1)key|=', '\n'.join(parts)+'\n    if((flags&1)||ph==1)key|=')
def newF(spec,bands=bandageF,fall=fallF,lens=None):
    def viz(b,k,v,x,y):
        def profile(s,r):
            p=bands(fall(s,b),k)
            p=supplyF(publishF(p,r,y),x)
            if v:p=curveF(p,r)
            return p if lens is None else lens(p,r)
        return profile
    if '/!'in spec:
        return FunctionType(releaseF.__code__,dict(releaseF.__globals__,lens_wrapF=viz),'release')(spec)
    form,extra=spec.split('~')
    x,y,b,k,v=map(int,extra.split('.'))
    return FunctionType(rootF.__code__,dict(rootF.__globals__,closedF=viz(b,k,v,x,y)),'roll')(form)
if __name__=='__main__':
    for u in sys.argv[1:]:newF(u)
~~~~~~

<a id="src-flight-py"></a>
## flight.py

[回到本节](README.md)

~~~~~~python
"""Paired property tests on the receiver (specifications, not proved entrance fees)."""
from ftest import *
from fring import trailF
def stationF(s):
    a=read(FD/'plumb.json')['bands']
    b=['{15,%s,%s,%s,%s}'%(g,h,x-1960,r) for _,g,h,x,r in a]
    s=between(s,'    constexpr int terms[][5]={','    for(auto &p:terms)',
              '    constexpr int terms[][5]={\n'+',\n'.join(b)+'};\n')
    return s
def strictF(s,t=0):
    # Permit the ± half equality on zero velocity; only reject the opposite sign.
    s=chan.inject(s,'if(n<0)w.u=cl(w.u,0);','''if(n<0)w.u=cl(w.u,0);
        if((n<0&&a.d<0)||(n>0&&a.u<0))continue;''')
    if t:
        s=s.replace('if(ph==1&&day<=28)key|=K(bool(a.wr[0]||a.wl[0]))<<57;', 'if(ph==1&&day<=28)key|=K(bool(a.wr[0]||a.wl[0]))<<61;')
    return s
def transitF(arg):
    gate,N,M,sty,t,mask,low,alt=arg.split('_')
    n,m,s,g,f=lowerF('_'.join([gate,N,M,sty,t,mask,low]))
    if int(N)>128:s=stationF(s)
    s=strictF(s,int(t)&1)
    rule=lanternF(int(alt))
    if rule:
        s=chan.inject(s,f'dataQ[max({low},t)+1-105].push_back(p);',
          '''int dt=max(LOW,t);
            RULE
            dataQ[dt+1-105].push_back(p);'''.replace('LOW',low).replace('RULE',rule))
    return n,m,s,g,f
def lanternF(x):
    if x==0:return ''
    if x==1:return 'if(h>=1170)dt=max(dt,120);'
    if x==2:return 'if(h>=1165||(h>=1146&&b.r>=450*XS))dt=max(dt,120);'
    if x==3:return 'if(h>=1160||b.r>440*XS)dt=max(dt,119);'
    if x==4:return 'if(h>=1184||b.r>451*XS)dt=max(dt,119);'
    if x==5:return 'if(b.r>430*XS)dt=max(dt,119);'
    if x==6:return 'if(h>=1170)dt=max(dt,118);if(b.r>=430*XS)dt=max(dt,114);'
    if x==7:return 'if(h>=1170)dt=max(dt,115);if(b.r>=430*XS)dt=max(dt,112);'
    if x==8:return 'if(b.r>500*XS)dt=max(dt,118);'
    if x==9:return 'if(h>=1170)dt=max(dt,124);if(b.r>=404*XS)dt=max(dt,122);'
    raise ValueError(x)
if __name__=='__main__':
    for spec in sys.argv[1:]:trailF(spec,transitF)
~~~~~~

<a id="src-flintel-py"></a>
## flintel.py

[回到本节](README.md)

~~~~~~python
"""Local advection grades. Hold six bits apart for exact permissions."""
from fring import *
def lintelF(spec):
    arg,mode=spec.rsplit('_',1);bits=int(mode)
    n,m,s,g,t=vesselF(arg+'_0')
    slots=[]
    if bits&1:
        slots.append('''    if(x>=80&&x<=176&&y<=126){
        int res=max<int>(a.r,a.wr[0]);
        key|=K(a.leg+2*a.i1)<<34;
        key|=K(bool(a.jump||a.half))<<36;
        key|=K(a.d>=0)<<37;
        key|=K(a.clk)<<38;
        if(res>730)key|=K(min(63,1+(res-730)/100))<<42;
        key|=K(bool(a.attack))<<48;
        key|=K(a.u>0)<<49;
        key|=K(a.wr[2]>0)<<50;
        key|=K(a.high)<<51;
        key|=K(a.ay/1150)<<55;
    }''')
    if bits&2:
        slots.append('''    if(x>=172){
        int h=max<int>(a.r,a.wr[0]);
        key|=K(a.leg+2*a.i1)<<34;
        key|=K(bool(a.jump||a.half))<<36;
        key|=K(a.u>=0)<<37;
        key|=K(a.clk)<<38;
        if(h>840)key|=K(min(63,(h-840)/124+1))<<42;
        key|=K(a.high)<<49;
        key|=K((a.wr[2]>0)+int(a.wr[1]>0)+int(a.wr[3]>0))<<53;
        key|=K(a.ay/1190)<<55;
    }''')
    if bits&4:
        slots.append('''    if(x>=20&&x<=85&&y<=167&&channel>1030){
        key|=K(a.clk>>1)<<38;
        key|=K((a.u>0)+2*(a.d>=0))<<34;
        key|=K(bool(a.jump||a.half))<<36;
        key|=K(min(63,1+(channel-1030)/225))<<42;
        key|=K(a.wr[1]>0)<<48;
    }''')
    if bits&8:
        slots.append('''    if(x>=60&&y<=156&&channel>1140){
        key|=K(a.jump)<<49;
        key|=K(a.ax/1100)<<53;
        key|=K(a.ay/990)<<55;
        key|=K(bool(a.attack))<<48;
    }''')
    s=chan.inject(s,'    if(mode&2)key|=', '    [[maybe_unused]] int channel=max<int>(a.r,a.wr[0]);\n'+'\n'.join(slots)+'\n    if(mode&2)key|=')
    return n,m,s,g,t
if __name__=='__main__':
    for k in sys.argv[1:]:trailF(k,lintelF)
~~~~~~

<a id="src-floft-py"></a>
## floft.py

[回到本节](README.md)

~~~~~~python
"""Replay of 6c cuts. Earlier billing, no late benefits without their date."""
from fverify import *
from flintel import lintelF
from fharbor import sharpenF
from fring import vesselF
import qhouse as qh
from types import FunctionType
def homeF(f,**kwargs):
    return FunctionType(f.__code__,dict(f.__globals__,QA=FS,VP=FT,**kwargs),f.__name__,f.__defaults__,f.__closure__)
judgeF=homeF(mk.auditR,readMaskQ=homeF(mk.readMaskQ))
COPPER={
    'lowA0':('a_220_0_0','finAhb',None),
    'lowA1':('a_220_1_1','finA1b','lowA0'),
    'lowA2':('a_220_7_3','finA2b','lowA1'),
    'lowA3':('a_220_1_2','finA3b','lowA2'),
    'lowA4':('a_219_1_3',None,'lowA3'),
    'lowB':('b_220_7_0',None,None),
    'highB0':('op_223_0_0','finBhb',None),
    'highB1':('op_223_1_1','finT1b','highB0'),
    'highB2':('op_223_7_3','finT2b','highB1'),
    'highB3':('op_223_1_2',None,'highB2'),
    'highA':('a2_223_0_0',None,None),
    'westC':('wab_191_15_0',None,None),
    'westB':('wop_197_15_0',None,None),
    'westA':('wr_197_15_0',None,None)}
def realA():
    _,m,s,g,_,_,extra,_=qh.verifySea()
    # Two late guards must use a new price; build the 223 program from
    # the same shelf without depending on the provisional copy.
    z=mk.sendQ(170,195,67,1)
    p=mk.postclockQ(mk.rushQ(mk.stagesZ(mk.taperQ(mk.fenceQ(z),170,150),0),150,170,1),29)
    need(mk.redH(p)==s,'earlier receipt')
    p=sharpenF(p,0)
    return 52,m,p,g,extra
def launchF(k):
    arg,tag,prior=COPPER[k]
    group,fee,mask,level=arg.split('_')
    if k=='highA':
        n,m,s,g,t=realA()
    else:
        if k.endswith('2'):fn=lintelF
        else:fn=vesselF
        n,m,s,g,_=fn(arg)
        west=group[0]=='w'
        groups=group[int(west):]
        names=[w for u in groups for w in mk.groupsZ(u).split('+')]
        hot=max(mk.latestQ(w)for w in names)
        limit=int(fee)-9 if west else min(195 if hot else 192,int(fee)-22)
        t=mk.filterQ(names,limit)
    return n,m,mk.redH(s),g,tag,prior,t,None
def replayF(a,ks):
    return {k:judgeF(k,a,launchF)for k in ks}
if __name__=='__main__':replayF(sys.argv[1],sys.argv[2:] or list(COPPER))
~~~~~~

<a id="src-fmouth-py"></a>
## fmouth.py

[回到本节](README.md)

~~~~~~python
"""The actual K launch. Carry the real 245 cells × all 75 labels in each.
When aiming at a cut, every original terminal check is at cap 114."""
from fstack import *
def firstF(s,key):
    a=[]
    if key&1:
        a.append('''    if(x>=88)flags|=1+2;
    if(x>=98&&y>=130&&channel>=860){
        if(y<=195)flags|=8;
        if(x>=136)flags|=32;
    }
    if(x<=137&&y>=166)flags|=4;''')
    if key&2:
        a.append('''    if(x>=97&&x<=161&&y>=134){
        flags|=1+2+4+8;
        if(channel>=730)flags|=32+128;
        if(y<=178)flags|=256;
    }
    if(x>124&&y<207&&a.high)key|=K(a.high)<<49;''')
    if key&4:
        a.append('''    if(x>=53&&x<=149&&y>=164&&y<=216){
        flags|=1+2+4+8;
        key|=K(a.leg+2*a.i1)<<55;
        if(channel>=920)flags|=32+16;
    }
    if(x<128&&y>=157){
        if(a.d>0)key|=K(min(15,(a.d-1)/898+1))<<49;
    }''')
    if key&8:
        a.append('''    if(x>=109&&x<=151&&y<=202){
        flags|=1+2+4+8+128;
        if(channel>590)flags|=32+16;
        key|=K(a.leg+2*a.i1)<<55;
        key|=K(a.ay/1201)<<49;
        key|=K(a.high)<<51;
    }''')
    if key&16:
        a.append('''    if(x>=84||y>=166)flags|=1+2+4+8;
    if(channel>680){
        flags|=32+128+256;
        if(x>=112&&y>=132)flags|=16;
    }
    if(a.high)key|=K(a.high)<<51;''')
    if key&32:
        a.append('''    if(x>=82&&x<=152&&y>=149&&y<=223){
        flags|=1+2+8+16+256;
        key|=K(a.ax/1150)<<34;
        key|=K(a.ay/1150)<<55;
        key|=K(1+min(63,max(0,channel-565)/49))<<42;
    }''')
    s=chan.inject(s,'    if((flags&1)||ph==1)key|=','\n'.join(a)+'\n    if((flags&1)||ph==1)key|=')
    return s
def primaryF(n,z,v,j):
    need(z==0,'at K')
    n,m,s,g=rollF(int(n),3,64,0,3)
    s=firstF(s,int(v))
    s=chan.inject(s,'    Tank u,v;src=&u;dst=&v;launch();','''    string depositF;
    depositF=string(argv[1])+".origin";Tank u,v;src=&u;dst=&v;launch();''')
    return n,m,s,g
class EmitF:
    def __init__(self,root):
        self.ceiling=116
        self.run=FunctionType(strataF.__code__,dict(strataF.__globals__,stageF=primaryF,startFile=lambda z:FT/'panel6b.out'),'root',strataF.__defaults__)
    def execute(self,spec,mod):
        return self.run(spec.lstrip('!'),spec.startswith('!'),mod)
rootF=FunctionType(crawlF.__code__,dict(crawlF.__globals__,WindowF=EmitF),'initialize')
def legF(call):
    form,b=call.split('~')
    x,y,t=map(int,b.split('.'))
    def profile(s,r):return supplyF(publishF(s,r,y),x)
    return FunctionType(rootF.__code__,dict(rootF.__globals__,closedF=profile),'primary')(form)
if __name__=='__main__':
    for k in sys.argv[1:]:legF(k)
~~~~~~

<a id="src-fnumber-py"></a>
## fnumber.py

[回到本节](README.md)

~~~~~~python
"""Check all height, order, cut-fee and horizon inequalities of Foundry.
This checks the calculations, NOT by itself the C# simulation relation."""
from fbase import *
from fractions import Fraction as R
import qfinance as fq
import wash_rules as wa
from qbase import atW,rangesW
from collections import Counter
import math
def programClockF():
    # t=0 is the trigger. At S_(t+8) first nonzero motion. Verify
    # integer shifts away from half-grid using the pre-existing independently
    # guarded dotnet Ease.SineIn samples, not a rounded velocity.
    w=wa.speed6()
    fp=P/'gateway/zipaudit.ps1'
    lines=json.loads(wa.subprocess.run(['pwsh','-NoProfile','-File',str(fp)],text=True,capture_output=True,check=True,timeout=25).stdout)
    a=[r for r in lines if r['s']==2]
    rate=w['motion']['2'][2][:8]
    need(len(a)==31 and rate==[8,18,29,39,49,59,69,79],'fast H movers')
    table=[]
    for i,p in enumerate(a[:9]):
        f=R(p['e'])*64
        j=round(f)
        need(abs(f-j)+R(1,32)<R(1,2),'quantized H')
        if i:need(f-R(a[i-1]['e'])*64>R(1,32),'forward')
        table.append([i+7,j,(abs(f-j)*10**6).__ceil__()])
    need([j for i,j,r in table]==[0,0,0,1,1,2,3,4,6],'first integer')
    # P15 reads after S14, the S15 motion itself cannot reach V.
    extra=[11,24,38,51,64,76,89]
    need(all(4*w>=5*x+2 for w,x in zip(extra,rate)),'effective speed (including hyper)')
    need(w['ages']==[4,6,10,12,15,18],'timer')
    offers=fq.chooseQ()
    # h>=122: only the two non-integer slots can matter inside the
    # challenge. Only P131/132 can see lift (<=18, even *1.25 <25).
    # Include ONE stored marker AND up to THREE new requests, not two!
    amounts=[[d,c,n,(2085 if n>24 else 1790)*(max(325,c)+41*n+2*25)]
             for d,l,h,x,c in offers for n in [132-d]]
    need(len(offers)==44 and min(t[0]for t in amounts)==105 and max(t[2]for t in amounts)==27
         and max(t[3]for t in amounts)==3705045 and max(t[3]for t in amounts)<62*59940
         and 1201**3<179*10**7 and 1201**4<2085*10**9 and 2134+3+5+62+7<2212,'late approach')
    return dict(sine=sh(fp),first=table,rate=rate,gift=extra,spacing=w['ages'],late=amounts)
def geometryF():
    city=fq.city
    terms=sorted([j['x'],-j['y'],j['width'],j['height'],j['nodes']]for j in city['6b']['entities']if j['type']=='zipMover')
    need(terms==[[2096,1152,32,16,[[2160,-1152]]],[2216,1160,40,16,[[2216,-1208]]]],'two cars')
    # x=2092..2132 at the sides and +/- 6. All checks are on the
    # reconstructed foreground, excluding the movers.
    free=[]
    for h in (6,11):
        draw=[rangesW([x for x in range(2084,2145)if atW(x,g,h)])for g in range(1121,1158)]
        need(all(row==[[2084,2144]]for row in draw),'no side squish or prior cling')
        free.append([h,2084,2144,1121,1157])
    focus=[]
    for j in city['6b']['entities']:
        if j['type']=='jumpThru':focus.append([j['x'],-j['y'],j['width']])
    need(sorted(focus)==[[2024,1288,16],[2032,1128,32],[2152,1288,16],[2160,1328,16]],'plates')
    need(not any(j['type']in ('spring','zipMover') for j in city['6a']['entities']) and
        not any(j['type']in ('jumpThru','zipMover')for j in city['6c']['entities']),'old charge')
    # A five-pixel main drop ending on the lowest K slice cannot
    # be a blocked step + slide. No plate here; check for either body.
    for h in (6,11):
        need(all(atW(x,g,h)for x in range(1644,1693)for g in (1119,1120)),'K tunnel')
    need(R(4473933,268435456)*240<4+R(1,3600),'down')
    return dict(station=terms,clear=free,boards=sorted(focus))
def scheduleF(start,n=44):
    tariff=[[start*1000]*12]
    for _ in range(n):
        u=[fq.pf.plus(w,[1288,1328])for w in tariff[-1]]
        tariff.append([u[11]]+[w+4001 for w in u[:10]]+[max(u[10:])+3170])
    return tariff
def heightF():
    w=[max(t) for t in scheduleF(1158)]
    limits=[[117+6,j,gate,w[j]]for j,gate in [(22,1243),(26,1254),(33,1291),(38,1307)]]
    need([e[-1]for e in limits]==[1241190,1253870,1282369,1305681] and all(z<gate*1000 for t,j,gate,z in limits),'H rate')
    tests=[]
    # The loose vertical test alone allows 137+8 -> 1243.
    # For that intact static branch use its *complete* rightward
    # traversal, covering every date through the actual cutoffs.
    bad=fq.waveZ(1211,8)[-1]
    need(bad==1243008,'capture the failed height-only comparison')
    for name,end in [('ash',161),('oak1',146),('ebb',145),('via',145)]:
        src=(FD/'sealed'/(name+'.cpp')).read_text(encoding='utf8')
        need('{137,1128,1210,2023,1132}'in src and 'z.date>='+str(end)in src and end<178,'whole stock')
    for r,h in [(133,1180),(131,1129)]:
        for bill,g in [(146,1243),(146,1254),(146,1291),(162,1307)]:
            final=fq.waveZ(h,bill-1-r,4001)[-1]
            need(final<1000*g,'vertical or late'+str((r,h,bill,g,final)))
            tests.append([r,h,bill,g,final])
    # The time of the *first* dangerous western extrusion is also priced.
    need(146+16==162 and 117+6+39==162,'late')
    arms=fq.cc.bill_gate6()['arms']
    need([a[0]for a in arms]==list(range(9,30))and all(t==109+d and h%1000==0 and
         133+d-1==t+23 for d,t,h,*_ in arms),'handoff calibration')
    early=max(fq.waveZ(h//1000,145-(133+d-1),5000)[-1]for d,t,h,*_ in arms if d<=13)
    need(early<1291000,'V before s0')
    return dict(cold=limits,loose=bad,full=scheduleF(1158,38),other=tests,upper=early,
        original=[[d,t,h]for d,t,h,*_ in arms])
def returnsF():
    arms=fq.cc.bill_gate6()['arms']
    W=cert('arcade6')['walk']['other']['rows']
    names=[' '.join(a)for a,b,c in W if len(a)<=4 and c is not None]
    need(names==['6a 6b 6c','s0 6b 6c','s0 6a 6b 6c','s0 7zb 6b 6c']and
        all(c is not None or b=='wall'for a,b,c in W if len(a)<=4),'walls')
    # Start at the low re-entry. Grant the first V at the instant of
    # entry (d=1). One late ambient slat credit is not given twice.
    def therm(n):
        return [[d,fq.waveZ(h//1000,n-d+1,5000)[-1]]for d,t,h,*_ in arms if d<=n+1]
    hot=therm(32)
    need(max(v for d,v in hot)==1299000<1304000 and
         fq.waveZ(1180,21,4001)[-1]<1304000,'new thermal phase')
    cold=fq.waveZ(1211,32,4001)
    pair=[[j,cold[j]+1000+(32-j)*4001]for j in range(33)]
    need(max(v for _,v in pair)==1354006<1371000 and cold[21]<1304000,'fresh low')
    need(1337+8*R(4001,1000)<1371 and 1329+10*R(4001,1000)<1371,'after touch')
    need(max(cold[i]+1000+(j-i)*4001 for j in range(25)for i in range(j+1))<1317000,'cold touch')
    need(max(-p[1] for p in fq.city['6b']['spawns'])==1312 and
        fq.waveZ(1313,6)[-1]+1000<1371000 and 26+27+21>=62,'reset')
    need(1337+8*R(4001,1000)<1371 and 1300+5*8<1371,'hot touch')
    # After the emergence of a new hot V, at least 33 to 6c.
    # Bound C at any intervening east date 33..40, not just the last one.
    high=[[m,max(v for _,v in therm(m))+1000+(40-m)*5000]for m in range(33,41)]
    need(max(v for m,v in high)<1371000 and 1211+32+5*5<1269,'turn ages')
    # Unconditional later histories.
    return dict(walk=names,entry=hot,turn=pair,lateTurn=high)
def tiersF():
    # K -> first 6c entry, then first departure, including prior cameras.
    # Rebuild in an earlier vestibule is priced by the same calendar or its 26.
    def tier(n,a,w=8):return [n,n+a,n+1,n+w]
    data={
      'regularA':[147+27+80,219+27+80,147+27+81,191+27+80],
      'regularB':[147+27+80,220+27+80,147+27+81,191+27+80],
      'hot':[153+23+80,223+23+80,153+23+81,197+23+80],
      'late':tier(225+80+2,21),
      'station':tier(174+80+26,27+21),
      's0':tier(146+157+1+1,21),
      'turn6a':[106+157+1+22,106+157+1+62,106+157+1+22+1,106+157+1+22+8],
      'armed6a':tier(141+157+1+6,21),
      'fourth':tier(146+40+4*37,15),
      'fifth':tier(105+40+5*37,15)}
    need(33+29==41+21==62,'cold and hot')
    need(all(z>=a for row in data.values()for z,a in zip(row,[254,326,255,286])),'minimum')
    return data
if __name__=='__main__':
    for v in [programClockF,geometryF,heightF,returnsF,tiersF]:
        print(v.__name__,list(v()))
~~~~~~

<a id="src-foffer-py"></a>
## foffer.py

[回到本节](README.md)

~~~~~~python
"""Date, side, and residual impulses at a first H witness. In particular this
is a way to pay for the precedence between two movement clocks."""
from fshuttle import *
from floft import mk
def firstF(s):
    s=chan.inject(s,'void early(int x,int y,int q,Sky a){',r'''ofstream fresh;uint64_t observed=0;
void early(int x,int y,int q,Sky a){''')
    # HX is an OUTLET, not an assertion of absence. Never relabel the
    # original hard terminal or its other callers. Charge every parent.
    s=chan.inject(s,'    if(hx){\n        terminal();',r'''    if(hx){
        req(parent==0&&support.empty(),"export from full traversal");
        tally(parent);exits++;
        int hdr[]={day+105,x+1960,g,q};
        fresh.write((char*)hdr,sizeof hdr);fresh.write((char*)&a,48);
        req(fresh.good(),"rider");observed++;''')
    s=chan.inject(s,'    loadQ(argv[1]);',r'''    fresh.open(string(argv[1])+".riders",ios::binary);req(fresh.good(),"report");
    loadQ(argv[1]);''')
    s=chan.inject(s,'    if(!support.empty()){',r'''    fresh.close();req(fresh.good()&&exits==observed,"numbers");
    if(!support.empty()){''')
    return s
def spillF(name,spec,flag):
    n,m,s,g,t=stakesF(spec)
    s=mk.redH(s)
    if flag:s=firstF(s)
    start=time.monotonic()
    with tempfile.TemporaryDirectory(dir=FT)as a:
        d=Path(a);p=d/'grid';p.write_text(g,encoding='utf8',newline='\n');t(d)
        try:
            b=chan.hall.compile(d,s)
            res=wsl(b,p,str(n),str(m),'0','-','-',timeout=530)
        except (subprocess.TimeoutExpired,subprocess.CalledProcessError)as exc:
            note=FT/f'{name}.{time.time_ns()}.note';note.write_text(f'{exc}\n{exc.stdout}\n{exc.stderr}',encoding='utf8')
            print(note.name,str(exc.stderr)[:430],str(exc.stdout)[-123:],flush=True);raise
        if flag:
            out=(d/'grid.riders').read_bytes()
            need(len(out)>0 and len(out)%64==0,'all riders')
            depositH(FT/(name+'.riders'),out,not (FT/(name+'.riders')).exists())
            events=np.frombuffer(out,dtype=st.statetypeQ())
            print('earliest',min(events['t']),len(events),'sides',set(map(int,events['q'])),flush=True)
    print(name,round(time.monotonic()-start,3),res.splitlines()[-1],flush=True)
    depositH(FT/(name+'.cert'),res.encode(),not (FT/(name+'.cert')).exists())
    return s,g,res
if __name__=='__main__':
    for text in sys.argv[1:]:
        k,w=text.split(':')
        spillF(k,w,'+H_'in w)
~~~~~~

<a id="src-fopen-py"></a>
## fopen.py

[回到本节](README.md)

~~~~~~python
from fbase import *
from wsail import projectW,safeW,namespaceW,project as schemaW
import qpurse as q
def projectF():
    h=dict(runC.__globals__,CT=FT)
    for f in (fileC,gridC,ledgeC,keysC,runC,multiC):
        h[f.__name__]=namespaceW(f,h)
    return h
editorF=projectF();multiF=editorF['multiC'];runF=editorF['runC']
q.pfm.su.rules['forge']='''if(channel>=1160 && x>=130)flags|=1;'''
def eastF(s,tier):
    if tier&1:
        s=mx.overlay(s,[
            ('    if(day<=6)key','''    key|=K(a.grace)<<57;
    key|=K(a.refund==12)<<60;
    if(day<=6)key'''),
            ('if(a.ground&&(q==F||q==R))break;', 'if(grace&&(q==F||q==R))break;'),
            ('if(!cell.in[1]&&!a.ground)for(int k:', 'if(!cell.in[1]&&!grace)for(int k:'),
            ('''    if(b.hop){
        b.reverse(100*XS);
        if(!t.can1[0]&&!t.can1[1])b.hop=0;
    }''','    if(b.hop)b.reverse(100*XS);')])
        s=directL(s)
        s=mx.overlay(s,[('if(b.hop==2)b.reverse(100*XS);','''if(b.hop==2){
        b.reverse(100*XS);if(!t.can1[0]&&!t.can1[1])b.hop=1;
    }'''),('if(b.refund){','if(b.refund&&(day==1||b.refund!=12)){')])
    if tier&2:s=safeW(tiltL(s))
    if tier&4:
        s=chan.inject(s,'    if(day<=6)key','''    if(x<=165){
        key|=K(a.i1+2*a.leg)<<55;
        key|=K(bool(a.attack))<<48;
        key|=K(bool(a.jump||a.half))<<37;
    }
    if(day<=6)key''')
    if tier&8:
        s=chan.inject(s,'    if(day<=6)key','''    if(x>=130&&channel>=930){
        key|=K(min(31,max(0,int(a.r)-891)/151))<<42;
        key|=K(bool(a.jump||a.half))<<37;
        key|=K(bool(a.wr[0]))<<32;
    }
    if(day<=6)key''')
    return s
def openF(n=110,t=3,m=64,plan='forge'):
    s=q.bounceK(q.slopeV(q.doorSource(plan,int(n),[])))
    s=eastF(s,int(t))
    return int(n),int(m),s,q.pfm.tu.across()
def examineF(code):
    multiF(code,openF)
if __name__=='__main__':
    for spec in sys.argv[1:]:examineF(spec)
~~~~~~

<a id="src-fpass-py"></a>
## fpass.py

[回到本节](README.md)

~~~~~~python
"""One test for getting lost west, another for an early visit to s0.
First direct activation times on late arrivals: pre-motion only."""
from fau import *
def roadF(v):
    w,n,key=v.split('.')
    term='E'if w=='Z'else w
    low=105 if w=='Z'else 117
    t,m,s,b,p=priceF(f'{term}_{n}_67_{key}_2_7-{low}_1180_{low}_440_{low}')
    if w=='Z':
        s=mx.overlay(s,[
        ('        if(g<=1210||g>=1296)return;', '''        if(g>=1291){early(x,y,q,a);return;}
        if(g<=1210)return;'''),
        ('if(max(g+1,1137)*1000+4001*(stopAt-day)<1254000)return;', 'if(max(g+1,1137)*1000+4001*(stopAt-day)<1269000)return;'),
        ('census(9,g-1000);early(x,y,q,a);return;', 'census(9,g-1000);return;')])
    return t,m,s,b,p
SAILS={
    'via':['Z.145.1',None,None],
    'endH':['H.120.0',None,None],
    'endV':['V.132.0',None,None]}
def paidG(w):
    cost,tag,old=SAILS[w]
    n,m,s,g,_=roadF(cost)
    def transfer(d,act):
        out=d/'grid.arm';out.write_bytes(gzip.decompress((FS/'year.gz').read_bytes()))
        need(sh(out)==read(FS/'year.json')['raw'],'ledger')
        return dict(ledger=sh(out),input=cost)
    return n,m,mk.redH(s),g,tag,old,transfer,None
if __name__=='__main__':
    act,*ks=sys.argv[1:]
    if act=='test':
        for k in ks:trailF(k,roadF)
    else:
        for k in ks or list(SAILS):judgeF(k,act,paidG)
~~~~~~

<a id="src-fpermit-py"></a>
## fpermit.py

[回到本节](README.md)

~~~~~~python
"""Splice only obligations with the SAME phase, X and g. A right velocity
bound in a witness is NOT an attainable arrival; both ends must overlap."""
from fdock import *
from fclock import *
import inspect
def postF(pairs,path=None):
    # (name, earliest admitted t, highest t, absolute horizon reduction)
    # Original date is not carried in this conservative publication.
    # It has been used by the suffix prover only.
    pieces=[]
    root=path or FT
    for w,lo,hi,b in pairs:
        a=np.fromfile(root/(w+'.demand'),dtype=st.statetypeQ())
        a['t']=np.minimum(a['t']-b,hi)
        a=a[a['t']>=lo]
        need((a['x']>=2012).all()and(a['x']<=2023).all()and(a['g']>=1128).all()and(a['g']<=1210).all(),'width')
        for k in ['ax','bx','ay','by','la','lb','lc','ld','ra','rb','rc','rd',
                  'hop','charged','ground','leg','i1','high','jump','half','refund','attack','kick','extra','i2']:
            a[k]=0
        a['clk'][a['q']==0]=0
        pieces.append(a)
    x=np.concatenate(pieces)
    # Deduplicate without any hashing.
    return np.unique(x)
def bandsF(spec):
    b,r,c=spec.split('-')
    periods={'t':(110,116),'a':(105,109),'q':(105,116)}
    suffix={'t':'','a':'0','q':''}
    return [(('temp' if u!='q'else 's')+code+(suffix[u] if u!='q'else '0'),*periods[u],int(a))for u in b for code,a in [('H',r),('V',c)]]
def matchF(s,n,z,scope,lower=0,quant=0):
    need(n>0 and scope>=105,'coverage')
    s=chan.inject(s,'void early(int x,int y,int q,Sky a){',r'''struct Offer{int until,pos,h,q;Sky a;};
static_assert(sizeof(Offer)==64);
namespace Future {
    vector<Offer> lookup[12*83*8];
    const vector<Offer>& bids(int X,int g,int q){return lookup[((X-2012)*83+g-1128)*8+q];}
    void open(string path){
        ifstream f(path+".ask",ios::binary);req(f.good(),"ask");
        Offer p;int i=0;
        while(f.read((char*)&p,sizeof p)){
            req(p.h>=1128&&p.h<=1210&&p.pos>=2012&&p.pos<=2023&&p.q>=0&&p.q<8,"terms");
            lookup[((p.pos-2012)*83+p.h-1128)*8+p.q].push_back(p);i++;
        }
        req(f.eof()&&f.gcount()==0&&i==TALLY,"orders");
    }
    bool owes(int pos,int h,int q,Sky a,int t){
        if(t<CUTOFF)return true;
        if(pos>2023||q>=8)return false;
        for(auto &p:bids(pos,h,q)){
            if(p.until<t||p.a.mark!=a.mark||(dash(q)&&p.a.clk!=a.clk))continue;
            if(a.r+p.a.l+XS<0||a.l+p.a.r+XS<0||a.u+p.a.d+YS<0||a.d+p.a.u+YS<0)continue;
            return true;
        }
        return false;
    }
}
void early(int x,int y,int q,Sky a){'''.replace('TALLY',str(n)).replace('CUTOFF',str(scope)))
    s=chan.inject(s,'    depositF=string(argv[1])','    Future::open(argv[1]);depositF=string(argv[1])')
    anchor='    if(!xx||int(a.l)+XS*(xx+1)<0)return;'
    return chan.inject(s,anchor,anchor+'\n    if(!Future::owes(u,h,q,a,t))return;')
def buildMatchF(base,request,permit=None):
    pack=bandsF(request) if permit is None else permit
    scope=min(r[1]for r in pack)
    ask=postF(pack)
    w=WindowF(base)
    # Only the caller can combine this date range with an unconditional map for later t.
    def patch(s):return matchF(s,len(ask),None,scope)
    from functools import partial
    w.run=partial(w.run,ask=ask)
    return w,patch
def testF(raw):
    base,req,phase=raw.split('/',2)
    board,patch=buildMatchF(base,req)
    return board.execute(phase,patch)
if __name__=='__main__':
    for arg in sys.argv[1:]:testF(arg)
~~~~~~

<a id="src-fpledge-py"></a>
## fpledge.py

[回到本节](README.md)

~~~~~~python
"""Restrict a query to a real time *interval*. Split Vx in exact,
closed, overlapping windows. The old price cap is intersected *first*."""
from fprice import *
from types import FunctionType
def windowF(task):
    job,low,hi,step=task.split(':')
    d,h,l=map(int,(low,hi,step))
    n,m,s,g=unpricedF(job)
    need(105<=d<=h<105+n and 0<=l<=1200,'paid interval')
    body=r'''            if(t<=THRU){
                p.date=max(t,FROM);
                for(int low=max(0,-int(b.l));low<=int(b.r);low+=STEP){
                    auto sub=p;
                    sub.a.l=-low;sub.a.r=min(int(b.r),low+STEP);
                    dataQ[p.date-104].push_back(sub);
                    ++countQ;
                }
            }'''.replace('THRU',hi).replace('FROM',low).replace('STEP',str(30001 if not l else l*6))
    s=chan.inject(s,'            dataQ[t-104].push_back(p);\n            ++countQ;',body)
    return n,m,s,g
windowCostF=FunctionType(costF.__code__,dict(costF.__globals__,unpricedF=windowF),costF.__name__,costF.__defaults__)
def paidF(text):
    name,task=text.split(':',1);k=name.lstrip('!')
    def rec(file,data):
        if file.exists():need(file.read_bytes()==data,file.name)
        else:file.write_bytes(data)
    if not name.startswith('!'):
        s,g,r,p=windowCostF(task,k)
        rec(FT/(k+'.price'),p);rec(FT/(k+'.min'),r.encode())
    s,g,r,p=windowCostF(task,k,'dual')
    rec(FT/(k+'.demand'),p);rec(FT/(k+'.max'),r.encode())
if __name__=='__main__':
    for z in sys.argv[1:]:paidF(z)
~~~~~~

<a id="src-fplumb-py"></a>
## fplumb.py

[回到本节](README.md)

~~~~~~python
"""Continue the old cumulative cap, limb by limb. The core and
 the older programs are not edited; run this file on its own."""
import sys, pathlib,tempfile
F=pathlib.Path(__file__).resolve().parent
sys.path.insert(0,str(F.parent/'vault6'))
import vault_late as v
b=v.b
def advance():
    body=b.change(b.wrap(),'n<=140','n<=224')
    body=b.change(body,'static bool send(int x,int f,int q,A p){','''struct Cut{int x,v,s;};
Cut caps[84];
static bool send(int x,int f,int q,A p){''')
    body=b.change(body,'        o.writes[key].grow(p);','''        o.writes[key].grow(p);
        require(h>=1128,"bottom");
        auto &u=caps[h-1128];
        u.x=max(u.x,a);u.v=max({u.v,int(p.r),int(p.l)});
        u.s=max({u.s,int(p.sr),int(p.sl)});''')
    body=b.change(body,'<<g.start.arc<<endl;', '''<<g.start.arc<<endl;
        if(o.read>=123)for(int j=0;j<=82;j++){
            auto &u=caps[j];
            cout<<"c "<<o.read<<' '<<1128+j<<' '<<u.x<<' '<<u.v<<' '<<u.s<<'\\n';
        }''')
    n=224
    with tempfile.TemporaryDirectory(dir=F/'work') as d:
        t=pathlib.Path(d)
        a,g,h=b.build(t,b.source(),b.landscape(),body)
        z=b.wsl(a,g,str(n),t/'unused',timeout=490)
    head,*lines=z.splitlines()
    rows=[list(map(int,l.split()))for l in lines if l[:1].isdigit()]
    cap=[list(map(int,l.split()[1:]))for l in lines if l.startswith('c ')]
    old=b.read(F.parent/'quarry6'/'late.json');small=b.read(v.VLT/'late.json')
    b.need(rows==old['rows']and len(rows)==n and head==f'{n} 20090 20090','same proof')
    b.need([[d,h]for d,h,*_ in cap]==[[d,h]for d in range(123,n+1)for h in range(1128,1211)],'columns')
    b.need(cap[:len(small['envelope'])]==small['envelope'],'earlier')
    paid=cap[-83:]
    bands=[]
    for k in range(8):
        spots=[i for i in paid if min((i[1]-1128)//10,7)==k]
        bands.append([k,min(i[1] for i in spots),max(i[1] for i in spots),max(i[2] for i in spots),1+max(max(i[3:])for i in spots)])
    print(bands,flush=True)
    return dict(head=head,src=h,columns=cap,bands=bands)
if __name__=='__main__':
    p=F/'plumb.json';new='--write'in sys.argv
    b.need(not(new and p.exists()),'new')
    b.record(p,advance(),new)
~~~~~~

<a id="src-fports-py"></a>
## fports.py

[回到本节](README.md)

~~~~~~python
"""Receive exactly the residual true-door cover, not the first, much larger
offer that happened to challenge it. Rules for side entry from qrelay."""
from fzero import *
def registerF(s,review):
    need(review,'export only after proof pass')
    s=chan.inject(s,'namespace Future {','''ofstream EastF;uint64_t movedF;
namespace Future {''')
    s=chan.inject(s,'    Future::open(argv[1]);','''    EastF.open(string(argv[1])+".port",ios::binary);
    req(EastF.good(),"port output");Future::open(argv[1]);''')
    s=chan.inject(s,'    if(!Future::owes(u,h,q,a,t))return;', '''    if(!Future::owes(u,h,q,a,t))return;
    int hdr[]={t,u,h,q};
    EastF.write((char*)hdr,16);EastF.write((char*)&a,48);movedF++;''')
    s=chan.inject(s,'    cout<<"Cleared "', '''    EastF.close();
    req(EastF.good()&&movedF==exits,"export");
    cout<<"Cleared "''')
    return s
def outletF(d,k,r):
    count=int(r.splitlines()[-1].split()[-1])
    p=d/'ground.port';q=FT/(k+'.port')
    need(p.stat().st_size==64*count,'count')
    if q.exists():need(sh(p)==sh(q),'replay')
    else:p.replace(q)
    print('East',count,sh(q),flush=True)
class PortF(ParcelF):
    def __init__(self,base):
        super().__init__(base)
        self.run=partial(self.run,land=outletF)
def unloadF(txt):
    la,x,form=txt.split('/',2)
    def direct(s,r):
        src=termsF(zeroF(s,int(la)),r,int(x),True)
        return registerF(src,r) if r else src
    return FunctionType(cashF.__code__,dict(cashF.__globals__,curveF=direct,ParcelF=PortF if '/!'in form else ParcelF),'bill')(form,*form.split('~'))
if __name__=='__main__':
    for z in sys.argv[1:]:unloadF(z)
~~~~~~

<a id="src-fprice-py"></a>
## fprice.py

[回到本节](README.md)

~~~~~~python
"""Inverse bound, *per invoice*; a support bit is NOT the price.
First produce time-to-failure via backward min on the coarse graph;
verification uses forward max of promised absolute dates. No edge
from the reverse sweep will have to be trusted."""
from fverify import *
def unpricedF(job):
    gate,N,M,l,t,mask=job.split('_')
    # no new paid assumptions apart from the old certified prices
    n,m,s,g,_=exchangeF(gate,N,M,l,t,mask,(105,1172,105,450,105))
    # parameter shipment is on its original date (or later original tariff).
    s=between(s,'            int when=max(t,p.h>=','            ++countQ;', '''            dataQ[t-104].push_back(p);
''')
    s=chan.inject(s,'        bank(x,y,p.q,p.a);', '''        req(p.date==int(day)+104,"payment date");
        bank(x,y,p.q,p.a);''')
    return n,m,s,g
def adjointF(s):
    # A direct arc goes through k, which may be a stale, unchanged entry;
    # it must have a price too, so log at the same call as hit().
    s=mx.overlay(s,[
        ('struct Layer{',r'''struct MemoF{
    unsigned from,count;
};
struct FieldF{
    vector<MemoF> v;
    vector<unsigned> links;
};
FieldF pricesF[200];bool trackF=false;
string baseF;
struct Layer{'''),
        ('if(recordArcs)here->edge[stage].link.push_back(to);',r'''if(recordArcs)here->edge[stage].link.push_back(to);
    if(trackF){
        req(stage==0&&recordArcs,"receipt phase");
        pricesF[day].links.push_back(to);
    }'''),
        ('        bank(x,y,p.q,p.a);',r'''        auto &h=pricesF[day];
        req(!trackF,"nested");
        unsigned i=h.links.size();
        trackF=true;bank(x,y,p.q,p.a);trackF=false;
        h.v.push_back({i,unsigned(h.links.size()-i)});'''),
        ('vector<char> back(const vector<char>& live){','vector<unsigned char> back(const vector<unsigned char>& live,int t){'),
        ('vector<char> cold(start.size());','vector<unsigned char> cold(start.size());'),
        ('if(k==~0u||live.at(k)){cold[i]=1;}', 'int x=k==~0u?t:live.at(k);if(x&&(!cold[i]||x<cold[i]))cold[i]=x;'),
        ('vector<char> yes(end);',r'''vector<unsigned char> yes(end);
    vector<vector<unsigned char>> billsF(stopAt+1);'''),
        ('yes=z.edge[j].back(yes);',r'''if(j==0){
                auto& row=pricesF[t];
                for(auto& invoice:row.v){
                    int quote=stopAt+1;
                    for(unsigned k=0;k<invoice.count;k++){
                        unsigned u=row.links.at(invoice.from+k);
                        int cost=u==~0u?t:yes.at(u);
                        if(cost)quote=min(quote,cost);
                    }
                    req(quote>=t&&quote<=180,"duration");
                    billsF[t].push_back(quote);
                }
            }
            yes=z.edge[j].back(yes,t);'''),
        ('sizes[j]=count(yes.begin(),yes.end(),1);','sizes[j]=yes.size()-count(yes.begin(),yes.end(),0);'),
        ('    req(storeLens.good(),"write");',r'''    req(storeLens.good(),"write");
    ofstream bill(baseF+".price",ios::binary);req(bill.good(),"new");
    for(auto &h:billsF)if(!h.empty())bill.write((char*)h.data(),h.size());
    bill.close();req(bill.good(),"bills");'''),
        ('    loadQ(argv[1]);',r'''    baseF=argv[1];loadQ(argv[1]);''')])
    return s
def propagateF(s):
    s=mk.redH(s)
    s=mx.overlay(s,[
        ('req(red<=1,"indicator");','req(red<=unsigned(stopAt+1),"date");'),
        ('b.prev|=prev;b.a.join(a);','b.prev=max(prev,b.prev);b.a.join(a);'),
        ('if(support.empty()||parent){','if(!parent||parent>unsigned(day)){'),
        ('void purchase();',r'''ifstream promisesF;ofstream marginF;
uint64_t grantsF=0,hazardsF=0;
void purchase();'''),
        ('        bank(x,y,p.q,p.a);',r'''        req(!parent,"clock sentinel");
        const int due=promisesF.get();
        req(due>=int(day)&&due<=int(stopAt+1),"invalid promise");
        grantsF++;
        if(due<=int(stopAt)){
            Receipt post=p;
            post.date=int(stopAt)+p.date-due;
            marginF.write((char*)&post,64);
            hazardsF++;
        }
        parent=due;bank(x,y,p.q,p.a);parent=0;'''),
        ('    loadQ(argv[1]);',r'''    loadQ(argv[1]);
    promisesF.open(string(argv[1])+".price",ios::binary);
    marginF.open(string(argv[1])+".demand",ios::binary);
    req(promisesF.good()&&marginF.good(),"files");'''),
        ('    if(!support.empty()){',r'''    req(support.empty()&&promisesF.peek()==EOF&&grantsF==countQ,"complete invoice file");
    marginF.close();req(marginF.good(),"margins");
    cout<<"Bills "<<grantsF<<' '<<hazardsF<<' '<<exits<<endl;
    if(!support.empty()){''')])
    return s
def costF(job,tag,kind='pilot',tar=None):
    n,m,s,g=unpricedF(job)
    src=propagateF(s) if kind!='pilot' else adjointF(s)
    tick=time.monotonic()
    raw=gzip.decompress((FS/'year.gz').read_bytes())
    need(digestH(raw)==read(FS/'year.json')['raw'],'root')
    with tempfile.TemporaryDirectory(dir=FT)as tmp:
        d=Path(tmp);p=d/'grid';p.write_bytes(g.encode())
        (d/'grid.arm').write_bytes(raw)
        file=d/'grid.price';exe=chan.hall.compile(d,src)
        if kind!='pilot':file.write_bytes(tar if tar is not None else (FT/(tag+'.price')).read_bytes())
        try:
            r=wsl('/usr/bin/prlimit','--as=11000000000','--',exe,p,str(n),str(m),'0',d/'graph' if kind=='pilot' else '-','-',timeout=522)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as ex:
            log=FT/f'{tag}-{kind}-{time.time_ns()}.log'
            log.write_text(str(ex)+'\n'+str(ex.stderr)+'\n'+str(ex.stdout),encoding='utf8')
            print(log.name,str(ex.stderr)[:410],str(ex.stdout)[-195:],flush=True)
            raise
        if kind=='pilot':
            result=file.read_bytes()
            print('min',tag,round(time.monotonic()-tick,2),len(result),min(result),max(result),flush=True)
        else:
            result=(d/'grid.demand').read_bytes()
            print('max',tag,round(time.monotonic()-tick,2),r.splitlines()[-2:],flush=True)
    return src,g,r,result
def studyF(arg):
    k,job=arg.split(':');price=FT/(k+'.price');tr=FT/(k+'.demand')
    def rec(file,data):
        if file.exists():need(file.read_bytes()==data,file.name)
        else:file.write_bytes(data)
    if not k.startswith('!'):
        s,g,r,p=costF(job,k);rec(price,p);rec(FT/(k+'.min'),r.encode())
    k=k.lstrip('!')
    s,g,r,p=costF(job,k,'dual')
    rec(FT/(k+'.demand'),p);rec(FT/(k+'.max'),r.encode())
if __name__=='__main__':
    for j in sys.argv[1:]:studyF(j)
~~~~~~

<a id="src-fprism-py"></a>
## fprism.py

[回到本节](README.md)

~~~~~~python
from fopen import *
def crestF(s):
    # Stop on the true aperture, not a clamped eastern overflight.
    return chan.inject(s,'    terminal();\n    if(victory<0)','''    if(y>120||day<105)return;
    terminal();
    if(victory<0)''')
def prismF(n,t=2,m=64,law='forge'):
    a,m,s,r=openF(n,t,m,law)
    return a,m,crestF(s),r
if __name__=='__main__':
    for l in sys.argv[1:]:multiF(l,prismF)
~~~~~~

<a id="src-frate-py"></a>
## frate.py

[回到本节](README.md)

~~~~~~python
"""Sealed time-labelled disjunctions. Regeneration uses only the last
source-checked register, formulas and these short scalar-price witnesses."""
from fclock import *
from collections import Counter
COST={
 'tempH0':'H_120_67_0_2_7:105:109:48/3',
 'tempH':'H_120_67_0_2_7:110:116:48/3',
 'tempV0':'V_132_67_0_2_7:105:109:60/1',
 'tempV':'V_132_67_0_2_7:110:116:60/1',
 'plainH':'H_120_67_0_2_7:110:116:48/0',
 'plainV':'V_132_67_0_2_7:110:116:60/0',
}
def annualF():return gzip.decompress((FS/'year.gz').read_bytes())
def printF(name,mode):
    z=COST[name]
    n,m,s,g=timedF(z)
    src=propagateF(s)
    basename=FS/name
    sticker=lambda suffix:basename.with_suffix(suffix)
    f=sticker('.bids.gz')
    p=sticker('.demand.gz')
    v=sticker('.result')
    if mode=='write':
        price=(FT/(name+'.price')).read_bytes()
        data=(FT/(name+'.demand')).read_bytes()
        log=(FT/(name+'.max')).read_bytes()
        for to,fm in [(f,gzip.compress(price,mtime=0)),(p,gzip.compress(data,compresslevel=4,mtime=0)),(v,log)]:
            if to.exists():need(to.read_bytes()==fm,'disjunction already exists')
            else:to.write_bytes(fm)
    price=gzip.decompress(f.read_bytes());data=gzip.decompress(p.read_bytes());log=v.read_bytes()
    if mode=='check':
        pg,gg,txt,j=budgetF(z,name,'dual',price)
        need(pg==src and gg==g and log==txt.encode() and data==j,'scalar price witness')
    y=log.decode().splitlines()
    need(len(y)==n+2 and y[-2].startswith('Bills ')and y[-1].startswith('Cleared '),'completed valuation')
    ns,nlive,terms=map(int,y[-2].split()[1:])
    need(ns==len(price) and nlive==ns-price.count(n+1)==len(data)//64 and 0<min(price)<=max(price)<=n+1,'discount resolutions')
    a=np.frombuffer(data,dtype=st.statetypeQ())
    table=[]
    j0=int(z.split(':')[1]);j1=int(z.split(':')[2])
    for t in range(j0,j1+1):
        e=a[a['t']>=t]
        table.append([t,len(e)]+([int(min(e['g'])),int(max(e['g'])),int(max(e['x'])),int(-max(e['l']))]if len(e) else []))
    r=dict(formula=z,kernel=digestH(src.encode()),grid=digestH(g.encode()),sales=read(FS/'year.json')['raw'],
           certificate=digestH(price),model=sh(f),response=sh(v),sketch=digestH(data),live=sh(p),
           issued=ns,failures=nlive,terminals=terms,costly=table,counts=sorted([int(j),int(n)] for j,n in Counter(price).items()),
           arcs=int(y[-1].split()[1]))
    return stampF(name+'-rates',r,mode)
def falseF(name,mode):
    f=FS/(name+'.bids.gz');z=COST[name]
    data=gzip.decompress(f.read_bytes());a=min(data)
    altered=data.replace(bytes([a]),bytes([a+1]))
    if mode=='read':res=read(FS/(name+'-over.json'))['error']
    else:
        try:budgetF(z,name,'over',altered)
        except subprocess.CalledProcessError as e:
            need(e.returncode==5,'rejection status')
            res=e.stderr.strip()
        else:raise ValueError('counterfeit accepted')
    need(res.split()[:4]==['failed','clearance',str(a),str(a+1)],'wrong cause')
    return stampF(name+'-over',dict(raised=data.count(a),original=digestH(data),modified=digestH(altered),error=res),mode)
if __name__=='__main__':
    for w in sys.argv[2:]or list(COST):
        if w[0]=='!':print(falseF(w[1:],sys.argv[1]))
        else:
            r=printF(w,sys.argv[1]);print(w,r['issued'],r['failures'],r['counts'],flush=True)
~~~~~~

<a id="src-frazor-py"></a>
## frazor.py

[回到本节](README.md)

~~~~~~python
from fdoors import *
def hazardF(s,sh=7):
    t='    if(m.poison){if(a.u<=0)return;a.d=cl(a.d,0);}'
    if sh&1:
      s=chan.inject(s,t,t+r'''
    // (2109,-1192), (2120,-1192), (2173,-1160), (2192,-1160)
    if((x>=146&&x<=155&&y>=203&&y<=221)||(x>=210&&x<=219&&y>=235&&y<=245)){
        if(a.l<=0)return;
        a.r=cl(a.r,0);
    }
    if((x>=157&&x<=166&&y>=203&&y<=221)||(x>=229&&x<=238&&y>=235&&y<=245)){
        if(a.r<=0)return;
        a.l=cl(a.l,0);
    }''')
    if sh&2:
      s=chan.inject(s,'a.can5[k]=true;',r'''int w=x+5*d;
                    bool covered=k?((w>=146&&w<=155&&y>=201&&y<=221)||(w>=210&&w<=219&&y>=233&&y<=245)):
                             ((w>=157&&w<=166&&y>=201&&y<=221)||(w>=229&&w<=238&&y>=233&&y<=245));
                    if(!covered||u<=3)a.can5[k]=true;''')
    if sh&4 and 'auto upside='not in s:
      s=chan.inject(s,t,t+'''    // downward spike
    if(x>=149&&x<=163&&y>=219&&y<230){
        if(a.d<=0){a.leg=0;if(y<225)a.i1=0;}
        else if(!a.i1||y<225)a.u=cl(a.u,0);
        if(!a.i1&&!a.leg)return;
    }''')
    if sh&8:
       s=chan.inject(s,'    if(day<=6)key|=', '''    if(x<=154&&y<275){
        key|=K(a.i1+2*a.leg)<<55;
        key|=K(bool(a.half||a.jump))<<37;
        if(a.r>900)key|=K(min(30,(a.r-895)/144))<<42;
    }
    if(day<=6)key|=''')
    return s
def razorF(arg):
    u,t=arg.rsplit('_',1)
    n,m,s,w,f=openB(u)
    return n,m,hazardF(s,int(t)),w,f
if __name__=='__main__':
    for u in sys.argv[1:]:frameF(u,razorF)
~~~~~~

<a id="src-freplay-py"></a>
## freplay.py

[回到本节](README.md)

~~~~~~python
"""Redeem an authenticated prefix from that same proof branch. Cross
all horizons only where the paid cut is valid, never import a game save."""
from fattach import *
from fcensus import rateAllF,attachF
class ParcelF(WindowF):
    def __init__(self,k):
        self.base=k;self.ceiling=114
        def start(z):
            need(z==66 and k.startswith('wing'),'branch')
            return FT/(k+'.ammo')
        self.start=start
        def local(f,**kw):return FunctionType(f.__code__,dict(f.__globals__,startFile=start,**kw),f.__name__,f.__defaults__)
        self.header=local(stageF)
        self.run=local(strataF,stageF=self.header)
    def execute(self,spec,mod):
        return self.run(spec.lstrip('!'),spec.startswith('!'),mod)
def cashF(s,form,nums):
    x,y,tex,law=map(int,nums.split('.'))
    board,claim,code=form.split('/',2)
    w=ParcelF(board)
    if claim=='test':
        rows=rateAllF()
        mod=lambda s:attachF(matchF(s,len(rows),0,105))
    else:
        pack=bandsF(claim)
        rows=postF(pack)
        mod=lambda s:matchF(s,len(rows),0,min(h[1]for h in pack))
    def lens(s,r):
        s=shapeF(s,tex)
        s=supplyF(publishF(s,r,y),x)
        if law:s=curveF(s,r)
        return s
    w.run=partial(w.run,ask=rows,tunnel=lens)
    return w.execute(code,mod)
if __name__=='__main__':
    for z in sys.argv[1:]:cashF(z,*z.split('~'))
~~~~~~

<a id="src-fretail-py"></a>
## fretail.py

[回到本节](README.md)

~~~~~~python
"""A query carried from an exact-date, all-contributors 66 cut.
For short dash permissions hidden by the maxFall adaptation, widen on entry.
Binary observation colors in bit 63 do not constrain any input."""
from freplay import *
def termsF(s,r,tag,law):
    if tag&1:
        s=chan.inject(s,'        inlet=k>>63;\n        int x=X(k)', '''        a.i2=18;
        inlet=k>>63;
        int x=X(k)''')
    if tag&2:
        s=chan.inject(s, '        src->put(address(x,y,q,a,0),a,0);cnt++;','''        inlet=(y>123);
        src->put(address(x,y,q,a,0),a,0);cnt++;''')
    if tag&4:
        # Split the central horizontal approach by lifetime and residue.
        s=chan.inject(s,'    if((flags&1)||ph==1)key|=', '''    if(x>=205&&x<=280&&y<=130){
        key|=K(bool(a.wr[0]))<<32;
        key|=K(a.leg+2*a.i1)<<55;
        if(a.grace||a.charged||a.r>=1380){
            key|=K(a.clk)<<38;
            key|=K(a.ax/1410)<<34;
            key|=K(a.ay/1201)<<52;
            key|=K(a.jump+a.half)<<48;
        }
    }
    if((flags&1)||ph==1)key|=''')
    return curveF(s,r)if law else s
def tradeF(tag,law):
    def gen(s,r):return termsF(s,r,tag,law)
    return FunctionType(cashF.__code__,dict(cashF.__globals__,curveF=gen),'review')
def varyF(txt):
    c,z=txt.split('/',1)
    return tradeF(int(c),True)(z,*z.split('~'))
if __name__=='__main__':
    for z in sys.argv[1:]:varyF(z)
~~~~~~

<a id="src-fring-py"></a>
## fring.py

[回到本节](README.md)

~~~~~~python
"""Keep temporal descent, supply, and position replay independent."""
from fharbor import *
import qhot as hot
def vesselF(arg):
    family,time,mask,tier=arg.split('_');v=int(mask);t=int(tier)
    if family=='a2':
        n,m,s,geo,f=hot.supply2Q('blue',170,int(time),0)
        s=sharpenF(s,v)
    elif family.startswith('w'):
        n,m,s,geo,f=portF('_'.join([family[1:],time,str(int(family=='wop')),mask]))
    else:n,m,s,geo,f=eastP('_'.join([family,time,'0',mask]))
    if t:
        need(not (v&4),'clock visibility at late stage')
        s=mk.stagesZ(s,t)
    return n,m,s,geo,f
def trailF(spec,motor=vesselF):
    name,job,*prev=spec.split(':')
    n,m,s,g,t=motor(job)
    return q.trialsH(name,n,m,s,lens=name.endswith('b'),hist=name.endswith('h'),folder=FT,
           prior=FT/(prev[0]+'.bin')if prev else None,footprint=g,extra=t,timeout=523)
if __name__=='__main__':
    for u in sys.argv[1:]:trailF(u)
~~~~~~

<a id="src-fsecond-py"></a>
## fsecond.py

[回到本节](README.md)

~~~~~~python
"""Re-price newly offered projected moves on the same static receiver.
Never attach the limit of a later sale to a different original row."""
from fshuttle import *
import inspect
def price2F(k):
    z=inspect.getsource(costF);g=dict(costF.__globals__,unpricedF=lambda w:stakesF(k+'+'+w)[:4],buyF=buyF,root_portal=k)
    z=between(z,'    raw=gzip.decompress','    with tempfile.TemporaryDirectory',r'''    raw=buyF(root_portal).tobytes()
''')
    exec(z,g)
    return g['costF']
def dual2F(txt):
    script,k,order=txt.split(':')
    return FunctionType(paidF.__code__,dict(paidF.__globals__,windowCostF=price2F(k)),'customer')(script+':'+order)
if __name__=='__main__':
    for v in sys.argv[1:]:dual2F(v)
~~~~~~

<a id="src-fshuttle-py"></a>
## fshuttle.py

[回到本节](README.md)

~~~~~~python
"""What if the cheaper inputs are those from the true K clock rather than
the first rule donating their rights? Forward sale of the residual only."""
from fports import *
from floft import judgeF
def buyF(k,path=None):
    v=np.frombuffer((path or FT/(k+'.port')).read_bytes(),dtype=st.statetypeQ())
    need(len(v)>0 and min(v['t'])>=105 and max(v['t'])<=114,'dates')
    need(set(v['q']).issubset({0,4,5,6,7})and min(v['x'])>=2012 and max(v['x'])<=2023,'modes')
    need(min(v['g'])>=1128 and max(v['g'])<=1210,'heights')
    need(max(v['l'])<=0 and max(v['ra'])==max(v['la'])==0 and max(v['kick'])==max(v['high'])==0,'cold')
    need(max(v['u'][v['q']==0],default=0)<=7200 and max(v['d'][v['q']==4],default=-10182)<=-10182
         and max(v['u'][v['q']==6],default=-10182)<=-10182 and max(v['refund'])<12,'launch')
    w=np.unique(v)
    return w
def stakesF(task):
    k,cmd,lo,hi,step,sig,zero=task.split('+')
    s0=f'{cmd}:{lo}:{hi}:{step}/{sig}'
    assert cmd[0]in 'HV'
    n,m,s,g=timedF(s0)
    if int(zero):s=zeroF(s,int(zero))
    def add(d): (d/'grid.arm').write_bytes(buyF(k).tobytes())
    return n,m,s,g,add
if __name__=='__main__':
    for z in sys.argv[1:]:trailF(z,stakesF)
~~~~~~

<a id="src-fslit-py"></a>
## fslit.py

[回到本节](README.md)

~~~~~~python
"""Cut-closed and portable, including the *initial* seam. A suffix can bound a
prefix without requiring that its whole successor path be replayed there."""
from fpermit import *
from functools import partial
def closedF(s,review):
    if review:
        return chan.inject(s,'warrant.init(argv[5]);support.resize(1);',r'''warrant.init(argv[5]);support.resize(1);''').replace(
          'if(day>1){warrant.load();claimed+=warrant.raw.size();}',
          'if(day>0){warrant.load();claimed+=warrant.raw.size();}').replace(
          'warrant.active&&day>=2&&screen(day-1)','warrant.active&&day>=1&&screen(day-1)')
    return chan.inject(s,'    for(int t=1;t<=stopAt;t++){\n        auto&v=kept','    for(int t=0;t<=stopAt;t++){\n        auto&v=kept')
def wallF(s,d,absEnd):
    # d is the future's first global date inclusive here, e.g. 66.
    # Common 105..116 question leaves this checkpoint and no acceptance early.
    need(d<105 and absEnd>=105,'nonterminal')
    s=chan.inject(s,'    int n=stopAt-day;',f'''    int n=stopAt-day+{absEnd-d};''')
    marker='    if(!permitted(x,y,q,a))return;'
    s=chan.inject(s,marker,'''    if(day==stopAt){
        Sky b=a;
        if(!nextF.limit(x,y,q,b))return;
        terminal();
        if(victory<0){victory=parent;finalKey=key;finalA=a;}
        return;
    }
'''+marker)
    s=chan.inject(s,'    depositF=string(argv[1])', '    nextF.init((string(argv[1])+".ask").c_str()); nextF.load(); depositF=string(argv[1])')
    # nextF is a late declaration in all program types.
    return s
def crawlF(tag):
    # base/matrix/spec format. A legacy input file uses @start;
    # closed-head inputs use @start-1 (one extra header).
    src,matrix,cmd=tag.split('/',2)
    k,num,prior=cmd.lstrip('!').split(':')
    end,z,v,w=map(int,num.split('_'))
    if matrix[0]=='<':
        horizon,tail=matrix[1:].split(',')
        front=WindowF(src)
        need(end<105 and int(horizon)<=front.ceiling,'precedent')
        piece=FT/(tail+'.dat')
        with open(piece,'rb')as f:
            a=f.read(4);n=int.from_bytes(a,'little')
            p=a+f.read(n*32);need(n and len(p)==4+n*32,'cut guard')
        class Buf:
            def tobytes(self):return p
        front.run=partial(front.run,ask=Buf())
        def mod(s):return wallF(s,end,int(horizon))
        def seal(s,r):return chan.inject(closedF(s,r),'AtlasL inL,warrant;', 'AtlasL inL,warrant,nextF;')
    elif matrix[0]=='=':
        front=WindowF(src)
        def mod(s):return fareF(s,matrix[1:])
        seal=closedF
    else:
        front,mod=buildMatchF(src,matrix)
        seal=closedF
    front.run=partial(front.run,tunnel=seal)
    return front.execute(cmd,mod)
if __name__=='__main__':
    for k in sys.argv[1:]:crawlF(k)
~~~~~~

<a id="src-fspot-py"></a>
## fspot.py

[回到本节](README.md)

~~~~~~python
"""Sharpen selected causal links, not the geometry at every position."""
from fsweep import *
def spotF(s,focus):
    focus=int(focus)
    s=s.replace('    if(day<=6)key|=K(inlet)<<63;', '''    key|=K(inlet)<<63;''')
    lines=[]
    if focus&1:
        lines.append('''    if(day<=37){
        flags|=1|2;
        if(day>14&&x<=138){
            key|=K(min(int(a.clk),12))<<38;
            key|=K(bool(a.attack))<<48;
            key|=K(a.i1+2*a.leg)<<55;
        }
    }''')
    if focus&2:
        lines.append('''    if(x>=100&&x<=256&&y<=205){
        if(a.u>0&&q==N)flags|=8;
        if(q==N&&y>=114){
            key|=K(bool(a.attack))<<48;
            key|=K(a.high>6)<<49;
            key|=K(a.u>105*YS)<<52;
        }
        if(q==N&&a.r>500&&y<160)key|=K(min(31,(a.r-490)/96))<<42;
    }''')
    if focus&4:
        lines.append('''    if(x>=205){
        flags|=1+2+8+16;
        if(a.r>1100)key|=K(1+min(61,max(0,int(a.r)-1100)/45))<<42;
        key|=K(a.i1+2*a.leg)<<55;
        key|=K(bool(a.jump))<<48;
    }''')
    if focus&8:
        lines.append('''    if(x>=118&&x<=183&&y>=118&&y<=214){
        flags|=1+2+8+16;
        key|=K(a.high)<<51;
        key|=K(bool(a.attack))<<48;
        key|=K(a.i1+2*a.leg)<<55;
    }''')
    if focus&16:
        lines.append('''    if(x>=148&&x<=258&&y<132){
        flags|=1+2+8+16;
        key|=K(a.jump)<<51;
        key|=K(bool(a.attack))<<48;
        key|=K(a.i1+2*a.leg)<<55;
        key|=K(a.ay/1081)<<49;
    }''')
    s=chan.inject(s,'    if((flags&1)||ph==1)key|=', '\n'.join(lines)+'\n    if((flags&1)||ph==1)key|=')
    return s
def lampF(n,t,m,v,name='forge'):
    n,m,s,b=fanF(n,t,m,name)
    return n,m,spotF(s,v),b
if __name__=='__main__':
    for l in sys.argv[1:]:multiF(l,lampF,seal=fseal)
~~~~~~

<a id="src-fstack-py"></a>
## fstack.py

[回到本节](README.md)

~~~~~~python
"""A certificate may take simultaneous necessary conditions from different
segments; striding across a seam always reuses the earlier physical prefix,
not donor velocities extrapolated from it."""
from fcurve import *
def pagesF(file):
    with open(FT/(file+'.dat'),'rb')as f:
        while u:=f.read(4):
            n=int.from_bytes(u,'little');v=f.read(n*32)
            need(len(u)==4 and len(v)==n*32,'nonempty')
            yield u+v
def panelF(file,spans,first,end):
    # Stitch by the numbered update, inclusive. The final stored page is
    # empty except if linked to a second block; no state is read after exit.
    ranges={}
    for u,start,last in spans:
        pages=list(pagesF(u))
        rows={int(y[1]):int(y[3]) for z in (FT/(u+'.out')).read_text().splitlines() if (y:=z.split())and y[0]=='V'}
        need(start>=first and last<end and len(pages)>last-start,'interval')
        need(all(len(pages[j])==4+rows[j]*32 for j in range(last-start+1)), 'not a certified day')
        for j in range(start,last+1):
            need(j not in ranges,'two prices')
            ranges[j]=pages[j-start]
    candidate=b''.join(ranges[j]for j in range(first,end))+b'\0'*4
    out=FT/(file+'.dat')
    if out.exists():need(out.read_bytes()==candidate,'union')
    else:out.write_bytes(candidate)
    return digestH(candidate)
def composeF(road='tower',tail='bell2b'):
    p=panelF(road,[('arch1b',54,65),(tail,66,113)],54,114)
    return p
if __name__=='__main__':print(composeF(*sys.argv[1:]))
~~~~~~

<a id="src-fstatic-py"></a>
## fstatic.py

[回到本节](README.md)

~~~~~~python
"""Continue dominance without pretending to shift vehicle phase; offer a later
chronology for every rare approach, not a synthetic all-state tail."""
from fdoors import *
import qstock as st
def temporalF(k,n):
    n=int(n);ss=q.receiptQ(n)
    need(ss==q.receiptQ(127),'invisible horizon')
    v=q.trialsH(k,n,64,ss,arms=True,folder=FT,footprint=q.pfm.tu.across(),timeout=512)
    a=st.np.frombuffer((FT/(k+'.arm')).read_bytes(),dtype=st.statetypeQ())
    print('records',len(a),list(map(int,sorted(set(a['q'])))),int(max(a['t'])),int(max(a['high'])),int(max(a['x'])),int(max(a['u'][a['q']==0])))
    print(v.splitlines()[-3][:117])
if __name__=='__main__':
    temporalF(*sys.argv[1:3])
~~~~~~

<a id="src-fstrata-py"></a>
## fstrata.py

[回到本节](README.md)

~~~~~~python
"""Short-horizon transfers issued by date, with exact, clean full-state origins."""
from fwater import *
def stageF(n,zone,v,opts=0):
    n,zone,v,opts=map(int,(n,zone,v,opts))
    need(0<zone<=n and zone%6==0 and n<=116 and n-zone>=2,'aperture')
    n,m,s,g=rollF(n,3,64,2,3)
    s=between(s,'void launch(){','#ifndef PROFILE',r'''string depositF;
struct CutF{K id;Sky a;};
void launch(){
    ifstream in(depositF,ios::binary);
    req(in.good(),"cut origin");
    K k;Sky a;long cnt=0;
    while(in.read((char*)&k,8)){
        in.read((char*)&a,48);
        req(in.good()&&a.kick<16&&a.grace<=5&&(a.i1||a.leg),"cut row");
        inlet=k>>63;
        int x=X(k),y=Y(k),q=phase(k);
        req(x>=20&&x<=404&&y>=6&&y<=239&&q<=L,"location");
        src->put(address(x,y,q,a,0),a,0);cnt++;
    }
    req(!in.gcount()&&in.eof()&&cnt==EXPECTED,"start count");
    cout<<"Initial "<<CNTDATE<<" "<<cnt<<endl;
}
'''.replace('EXPECTED',str(startFile(zone).stat().st_size//56)).replace('CNTDATE',str(zone)))
    s=mx.overlay(s,[
        ('    Tank u,v;src=&u;dst=&v;launch();','    depositF=string(argv[1])+".origin";Tank u,v;src=&u;dst=&v;launch();'),
        ('if(y>120||day<105)return;',f'if(y>120||day+{zone}<105)return;'),
        ('    const int t=day,h=1248-y,',f'    const int t=day+{zone},h=1248-y,')])
    if v:
        s=spotF(s,v)
    if opts:
        s=tuneF(s,opts)
    # No change in the cost of a session, nor in a day tag of a real terminal.
    return n-zone,m,s,g
def startFile(z):return FT/f'note4b-cut-{z}'
def tuneF(s,v):
    a=[]
    if v&1:
        a.append('''    if(x>=183&&y<=126&&channel>1200){
        key|=K(1+min(63,(channel-1200)/148))<<42;
        key|=K(a.clk)<<38;
        key|=K(a.i1+2*a.leg)<<55;
        key|=K(bool(a.jump))<<48;
        key|=K(a.wr[1]>1220)<<52;
    }''')
    if v&2:
        a.append('''    if(x>=185&&y<=148&&x<=256){
        key|=K(a.jump)<<48;
        key|=K(a.high)<<52;
        key|=K((a.wr[2]>0)+(a.wr[1]>0)+(a.wr[3]>0))<<34;
        key|=K(a.ay/1230)<<36;
        key|=K(a.clk)<<38;
        key|=K(min(63,max(0,channel-800)/92))<<42;
    }''')
    if v&4:
        a.append('''    if(x<225&&y<=172){
        key|=K((a.d>=0)+2*(a.u>0))<<49;
        key|=K(bool(a.half||a.jump))<<37;
        if(channel>790)key|=K(min(63,(channel-780)/126+1))<<42;
        key|=K(min(7,int(a.clk+1)/2))<<38;
        key|=K(bool(a.leg)+2*bool(a.i1))<<55;
    }''')
    return chan.inject(s,'    key|=K(inlet)<<63;', '\n'.join(a)+'\n    key|=K(inlet)<<63;')
def removeF(ancestor,s):
    idx=0
    with open(ancestor,'rb')as f:
        for _ in range(s):
            u=f.read(4);need(len(u)==4,'skip')
            n=int.from_bytes(u,'little')
            f.seek(32*n,1)
        return f.read()
def strataF(spec,review=False,modifier=None,ask=None,tunnel=None,land=None):
    k,arg,prev=spec.split(':')
    n,z,v,u=map(int,arg.split('_'))
    num,m,s,g=stageF(n,z,v,u)
    if modifier:s=modifier(s)
    s=fseal(s,review,61)
    if tunnel is not None:s=tunnel(s,review)
    lens=k.endswith('b')
    out=FT/(k+('.chk'if review else'.out'));dat=FT/(k+'.dat')
    need(not out.exists()or review,'issued')
    need(not lens or review or not dat.exists(),'new')
    t0=time.monotonic()
    with tempfile.TemporaryDirectory(dir=FT)as tmp:
        d=Path(tmp);p=d/'ground';p.write_bytes(g.encode())
        if ask is not None:(d/'ground.ask').write_bytes(ask.tobytes())
        (d/'ground.origin').write_bytes(startFile(z).read_bytes())
        path='-'
        if prev:
            name,_,start=prev.partition('@')
            path=d/'mask';path.write_bytes(removeF(FT/(name+'.dat'),z-int(start or '0')))
        try:
            binary=chan.hall.compile(d,s)
            r=wsl('/usr/bin/prlimit','--as=10995116278','--',binary,p,str(num),str(m),str(int(k.endswith('h')and not review)),dat if lens else '-', '-',path,timeout=515)
        except (subprocess.TimeoutExpired,subprocess.CalledProcessError)as ex:
            j=FT/f'{k}-bridge-{time.time_ns()}.log';j.write_text(str(ex)+'\n'+str(ex.stderr)+'\n'+str(ex.stdout),encoding='utf8')
            print(j.name,str(ex.stderr)[:458],str(ex.stdout)[-191:],flush=True)
            raise
        if land is not None:land(d,k,r)
    if out.exists():need(out.read_bytes()==r.encode(),'different')
    else:out.write_bytes(r.encode())
    a,b=samplesL(out)
    print(k,round(time.monotonic()-t0,2),max(max(w[1:5])for w in b),round(sum(w[1]for w in b)/1e6,3),
       [int(w.split()[1])+z for w in a if w.startswith('Goal ')][:4],
       a[-1]if review else dat.stat().st_size if lens else a[-1][:60],flush=True)
    return r
if __name__=='__main__':
    for u in sys.argv[1:]:strataF(u.lstrip('!'),u.startswith('!'))
~~~~~~

<a id="src-fsweep-py"></a>
## fsweep.py

[回到本节](README.md)

~~~~~~python
"""A cut set of transaction days. Empty layers between them licensed
unconditionally; continue to record *all* outgoing negative evidence."""
from fprism import *
def fseal(s,review,band):
    offer=int(band)%10
    take=int(band)//10
    s=ribbonsL(s,review,offer)
    # Omitted days are tagged 'unconditional'. Empty on an actual
    # slice still means 'no viable successors'.
    s=chan.inject(s,'AtlasL inL,warrant;',f'''AtlasL inL,warrant;
bool screen(int t){{return t%{max(1,take)}==0;}}''')
    s=mx.overlay(s,[
        ('if(day!=1&&inL.active)', 'if(day!=1&&screen(day-1)&&inL.active)'),
        ('if(!permitted(x,y,q,a)||!inL.allowed(x,y,q,a))return;',
         'if(!permitted(x,y,q,a)||(screen(day)&&!inL.allowed(x,y,q,a)))return;')])
    if review:
        s=chan.inject(s,'if(warrant.active&&day>=2&&!warrant.includes(', 'if(warrant.active&&day>=2&&screen(day-1)&&!warrant.includes(')
    else:
        s=mx.overlay(s,[
            ('vector<StampL> plane;', 'vector<StampL> plane;size_t entries=0;'),
            ('here=&dag[day];auto&v=here->plane;', '''here=&dag[day];here->entries=s.z.size();
    if(!screen(day-1))return;
    auto&v=here->plane;'''),
            ('req(yes.size()==z.plane.size(),"input");','''req(yes.size()==z.entries,"input");
        if(!screen(t-1)){z=Layer{};continue;}
        req(yes.size()==z.plane.size(),"printed");''')])
    return s
def fanF(*args):
    n,m,s,g=prismF(*args)
    # The extra marker for the retired east overflight experiment
    # was only ever used in the corner mask and optional bit. Static
    # grid, no bricks. Use the same plate for all histories.
    s=chan.inject(s,'a.kick|=128;x=404;', 'x=404;')
    return n,m,s,g
if __name__=='__main__':
    for l in sys.argv[1:]:multiF(l,fanF,seal=fseal)
~~~~~~

<a id="src-ftest-py"></a>
## ftest.py

[回到本节](README.md)

~~~~~~python
"""Hypothetical epoch shifts; acceptance results never used without a bridge."""
from frazor import *
def lowerF(text):
    raw,tmin=text.rsplit('_',1)
    gate,N,M,style,act,mask=raw.split('_');n=int(N)
    t=int(tmin)
    if gate in 'HV' and n>=128:
        # Use the same static-board kernel but make the chosen rider terminal.
        p=(gate=='V')
        u='B_'+N+'_'+'_'.join([M,style,act,mask])
        kd,m,s,g,z=razorF(u)
        s=chan.inject(s,'    if(bc){','    if('+('vx'if p else 'hx')+'){')
        s=chan.inject(s,'    if(max(g+1,1137)*1000+4001*(stopAt-day)<1243000)return;', '')
    else:
        kd,m,s,g,z=razorF(raw)
    need(t<=128,'instant')
    s=chan.inject(s,'dataQ[t+1-105].push_back(p);',f'dataQ[max({t},t)+1-105].push_back(p);')
    return kd,m,s,g,z
if __name__=='__main__':
    for j in sys.argv[1:]:frameF(j,lowerF)
~~~~~~

<a id="src-ftill-py"></a>
## ftill.py

[回到本节](README.md)

~~~~~~python
"""A first H at 121 is not necessarily covered by the <=120 contract.
Give it *all* projected earlier approaches, then reset just the H calendar.
No fictitious event moved before the true stationary history."""
from fdraw import *
def wholesaleF(spec):
    n,m,s,g=timedF(spec)
    s=zeroF(s,7)
    def ship(d):(d/'grid.arm').write_bytes(gzip.decompress((FS/'year.gz').read_bytes()))
    return n,m,s,g,ship
WHOLESALE='H_121_67_0_2_7:105:120:0/1'
runAllF=FunctionType(spillF.__code__,dict(spillF.__globals__,stakesF=wholesaleF),'all')
def laterF(h,tick=0):
    need(h==121,'day')
    n,m,s,g=recordHandF(h)
    s=mx.overlay(s,[
        ('hdr[0]>=117&&hdr[0]<=120','hdr[0]>=105&&hdr[0]<=121'),
        ('        if(hdr[0]!=121)continue;', '        // every static label by 121 is eligible')])
    return n,m,s,g
def sub(f,gl,env):
    return FunctionType(f.__code__,dict(gl,**env),f.__name__,f.__defaults__)
raw=inspect.getsource(wetF)
raw=raw.replace('h<=120','h<=121')
env=dict(globals(),recordHandF=laterF)
exec(raw,env)
wetAllF=env['wetF']
env['wetF']=wetAllF
src=inspect.getsource(runWetF).replace('nailH.riders','storeH.riders')
exec(src,env)
relayAllF=env['runWetF']
if __name__=='__main__':
    runAllF('storeH',WHOLESALE,True)
    relayAllF('storeMove','121_0_132')
def taintF(h,tick=0):
    # This clock is specifically h=121. P9=130. Until the end of
    # P8, a static execution licenses the prefix even for a true first
    # trigger shifted by earlier issue dates. Over-mark all Climb.
    n,m,s,g=laterF(h)
    s=chan.inject(s,'if(day<=6)key|=K(inlet)<<63;',
       'key|=K(inlet||q==C||(day>=8&&x<=184))<<63;')
    s=chan.inject(s,'    if(vx){','    if(vx){\n        if(day<=8||!inlet)return;')
    return n,m,s,g
newEnv=dict(env,recordHandF=taintF)
wetLateF=FunctionType(wetAllF.__code__,newEnv,'causal',wetAllF.__defaults__)
runLateF=FunctionType(relayAllF.__code__,dict(newEnv,wetF=wetLateF),'causalLate',relayAllF.__defaults__)
def colorF(h,tick=0):
    n,m,s,g=taintF(h,tick)
    s=chan.inject(s,'inlet||q==C||(day>=8&&x<=184)',
       'inlet||(q==C&&x<=180)||(day>=8&&x<=184)')
    return n,m,s,g
def paintF(f):
    v=FunctionType(wetAllF.__code__,dict(env,recordHandF=f),'mesh',wetAllF.__defaults__)
    return FunctionType(relayAllF.__code__,dict(env,wetF=v),'paint',relayAllF.__defaults__)
runColorF=paintF(colorF)
~~~~~~

<a id="src-fvelocity-py"></a>
## fvelocity.py

[回到本节](README.md)

~~~~~~python
"""Optional explicit upper envelope for Normal.maxFall.
Only for a new traversal from the entire K. i2 is no longer a short license
for 5px corrections: those will instead be free at near-zero vx.
The license at a jump or dash is irrelevant to this bound."""
from flattice import *
def limitF(s,r,code=1):
    # collision, jump etc do not reset the falling speed limit of Normal.
    need('        a.refund=12;a.attack=a.extra=a.i2=18;a.hop=2;' in s,'entire K')
    need('if(abs(d)==5&&!dash(q)&&!s.attack&&!s.extra&&!s.i2)continue;'in s,'license')
    s=s.replace('if(abs(d)==5&&!dash(q)&&!s.attack&&!s.extra&&!s.i2)continue;','')
    s=s.replace('b.i2=b.refund=0;','b.refund=0;')
    s=s.replace('s.attack=s.extra=s.i2=0;','s.attack=s.extra=0;')
    s=s.replace('a.attack=a.extra=a.i2=0;','a.attack=a.extra=0;')
    s=s.replace('p.attack=p.extra=p.i2=p.grace=0;','p.attack=p.extra=p.grace=0;')
    s=s.replace('z.attack=z.extra=z.i2=0;','z.attack=z.extra=0;')
    s=s.replace('z.i2=17;','').replace('v.i2=17;','').replace('v.mark=v.i2=0;','v.mark=0;')
    s=mx.overlay(s,[('a.attack=a.extra=a.i2=18;','a.attack=a.extra=18;a.i2=16;'),
        ('b.i2=dec(b.i2);','''// a.i2 is the verified maxFall cap, 160+5k up to minute roundoff.
    req(b.i2<=16,"maxFall input");
    if(q!=N)b.i2=0;
    else if(b.d>=160*YS)b.i2=min(16,int(b.i2)+1);
    else b.i2=dec(b.i2);'''),
        ('b.d=min(240*YS,int(p.d)+901);','''b.d=min(240*YS,max(int(p.d)-899,min(int(p.d)+901,160*YS+301*int(p.i2)+1)));''')])
    # No reset of MaxFall needed on entering climb (normal reentry pays).
    if code&2:
        s=chan.inject(s,'    key|=K(inlet)<<63;', '''    if(a.d>=6900&&day<=32)key|=K(a.i2/3)<<54;
    key|=K(inlet)<<63;''')
    return s
def flyV(arg):
    c,txt=arg.split('/',1)
    return newF(txt,lens=lambda s,r:limitF(s,r,int(c)))
if __name__=='__main__':
    for z in sys.argv[1:]:flyV(z)
~~~~~~

<a id="src-fverify-py"></a>
## fverify.py

[回到本节](README.md)

~~~~~~python
from fyear import *
FS=FD/'sealed'
FS.mkdir(exist_ok=True)
def stampF(target,context,mode):
    p=FS/(target+'.json')
    need(mode in ('read','write','check'),'command')
    keep(p,context,mode=='write')
    return read(p)
def reyearF(act):
    src=st.scalarQ(178)
    old=st.qpurse if hasattr(st,'qpurse')else q
    s0=q.receiptQ(178)
    grid=q.pfm.tu.across()
    flow=FS/'year.gz';note=FS/'year.log'
    if act!='read':
        start=time.monotonic()
        with tempfile.TemporaryDirectory(dir=FT)as work:
            p=Path(work);f=p/'grid';f.write_bytes(grid.encode())
            try:
                exe=chan.hall.compile(p,src)
                log=wsl(exe,f,'178','64','0','-','-',timeout=558).encode()
            except (subprocess.TimeoutExpired,subprocess.CalledProcessError)as exc:
                bad=FT/f'year-{time.time_ns()}.log'
                bad.write_text(str(exc)+'\n'+str(exc.stderr)+'\n'+str(exc.stdout),encoding='utf8')
                print(bad.name,str(exc.stderr)[:624],str(exc.stdout)[-230:]);raise
            raw=(p/'grid.arm').read_bytes()
            if act=='write':
                need(log==(FT/'year.out').read_bytes()and raw==yearF(),'register agreement')
                print('scalar pass',round(time.monotonic()-start,3),flush=True)
                depositH(flow,gzip.compress(raw,compresslevel=4,mtime=0),True)
                depositH(note,log,True)
            need(log==note.read_bytes() and raw==gzip.decompress(flow.read_bytes()),'register')
    log=note.read_bytes();raw=gzip.decompress(flow.read_bytes())
    a=st.np.frombuffer(raw,dtype=st.statetypeQ());rows=log.decode().splitlines()
    need(len(rows)==180 and rows[-1]=='excluded 178' and list(map(lambda l:int(l.split()[0]),rows[:-2]))==list(range(1,179)),'duration')
    need(len(a)==633678 and int(max(a['t']))==178 and set(a['q'])=={0,4,5,6,7},'modes')
    need(min(a['x'])>=2012 and max(a['x'])<=2023 and min(a['g'])>=1128 and max(a['g'])<=1210,'aperture position')
    need(max(a['l'])==max(a['la'])==max(a['ra'])==max(a['high'])==0,'sign, deposit, variable')
    need(all(max(a[z])==0 for z in ('rb','rc','rd','lb','lc','ld')),'no wall debt')
    need(max(a['u'][a['q']==0])<=7200 and max(a['d'][a['q']==4])<=-10182 and max(a['u'][a['q']==6])<=-10182,'heights')
    need(max(a['r'])<=1131*6 and max(a['refund'])<12,'tighten')
    res=dict(raw=digestH(raw),log=sh(note),archive=sh(flow),scalar=digestH(src.encode()),vector=digestH(s0.encode()),map=digestH(grid.encode()),
             entries=len(a),counts=rows[-2],root=int(rows[0].split()[1]),tallies=list(map(int,rows[-3].split()[15:18])),
             q={str(i):int(sum(a['q']==i))for i in [0,4,5,6,7]})
    need(res['root']==18375 and res['counts'].endswith(' 633678'),'counts')
    return stampF('year',res,act)
if __name__=='__main__':print(reyearF(sys.argv[1])['tallies'])
~~~~~~

<a id="src-fwater-py"></a>
## fwater.py

[回到本节](README.md)

~~~~~~python
"""Authoritative clean (not just similar) derivative rows of a chronological graph.
Keep every alternative on a certified cut. A start from a cut is priced at that
cut, not at the earliest date of the projection cell."""
from fcourse import *
mainF='note4b:112_3_64_2_3:61:panel6b'
slicesF=(54,66,72,84,96)
def captureF(s,cuts=slicesF):
    need(cuts and min(cuts)>6 and all(x%6==0 for x in cuts),'readings')
    s=chan.inject(s,'void drive(){',r'''string pathF;
ofstream poolF;
bool gateF(int t){return WHERE;}
void drive(){
    const bool probe=gateF(day-1);
    if(probe){
        req(warrant.active&&screen(day-1)&&!poolF.is_open(),"open gate");
        poolF.open(pathF+"."+to_string(day-1),ios::binary);
        req(poolF.good(),"trade");
    }
'''.replace('WHERE','||'.join(f'(t=={x})'for x in cuts)))
    s=chan.inject(s,'    Tank u,v;src=&u;dst=&v;launch();',r'''    pathF=string(argv[1])+".cut";
    Tank u,v;src=&u;dst=&v;launch();''')
    s=chan.inject(s,'infected+=parent;',r'''if(!parent&&probe){
            poolF.write((char*)&k,8);
            poolF.write((char*)&z.a,48);
        }
        infected+=parent;''')
    s=chan.inject(s,"        drive();",r'''        drive();
        if(poolF.is_open()){poolF.close();req(poolF.good(),"cut");}''')
    return s
def moorF(k=mainF,cuts=slicesF):
    tag,n,m,s,g,p,root,b=(*editorF['keysC'](k,rollF,True,fseal),None)
    s=captureF(s,cuts)
    t0=time.monotonic()
    dest=FT/(tag+'.chk')
    log={}
    with tempfile.TemporaryDirectory(dir=FT)as a:
        d=Path(a);f=d/'ground';f.write_bytes(g.encode())
        try:
            binary=chan.hall.compile(d,s)
            r=wsl(binary,f,str(n),str(m),'0',FT/(tag+'.dat'),p or '-',root or '-',timeout=520)
        except (subprocess.TimeoutExpired,subprocess.CalledProcessError)as ex:
            path=FT/f'{tag}-extract-{time.time_ns()}.log'
            path.write_text(str(ex)+'\n'+str(ex.stderr)+'\n'+str(ex.stdout),encoding='utf8')
            print(path.name,str(ex.stderr)[:400],str(ex.stdout)[-200:]);raise
        need('Cleared ' in r,'cut')
        if dest.exists():need(dest.read_bytes()==r.encode(),'changed receipt')
        else:dest.write_bytes(r.encode())
        for t in cuts:
            p=d/f'ground.cut.{t}'
            need(p.stat().st_size and p.stat().st_size%56==0,'capture')
            x=FT/f'{tag}-cut-{t}'
            if x.exists():need(sh(x)==sh(p),'same slice')
            else:p.replace(x)
            log[t]=[x.stat().st_size//56,sh(x)]
    print('cleared',round(time.monotonic()-t0,2),r.splitlines()[-1],[(a,b[0])for a,b in log.items()],flush=True)
    return log
if __name__=='__main__':moorF()
~~~~~~

<a id="src-fwest-py"></a>
## fwest.py

[回到本节](README.md)

~~~~~~python
"""Western 6c. Keep cold A/B separate from borrowed V."""
from fdoors import *
def westF(code):
    k,e=code.rsplit('_',1)
    n,m,s,g,f=mk.billWQ(k)
    if int(e)&1:s=safeW(tiltL(s))
    return n,m,s,g,f
if __name__=='__main__':
    for k in sys.argv[1:]:frameF(k,westF)
~~~~~~

<a id="src-fyear-py"></a>
## fyear.py

[回到本节](README.md)

~~~~~~python
"""Iterate a joint calendar with an independently reproduced forward register.
Assumed entrance cuts live separately and are not evidence by themselves."""
from flight import *
from fstatic import *
from qrelay import acceptQ
def yearF():
    return (FT/'year.arm').read_bytes()
def boothsF(n,rule):
    # (universal earliest, elevated threshold, elevated earliest,
    # east-speed threshold for late delivery, its earliest)
    col,gate,tall,horiz,fast=rule
    need(105<=col<=128 and tall>=col and fast>=col,'schedule')
    # Every grant is a disjunction: until date fast the upper bound
    # is capped outwards; after fast it is not constrained by this rider.
    return r'''            int when=max(t,p.h>=HEIGHT?ELEV:DAY);
            if(when>=FAST||b.r<=SPEED*XS){
                if(when<LAST)dataQ[when-104].push_back(p);
            }else{
                Receipt c=p;c.a.r=SPEED*XS;
                if(c.a.r+c.a.l>=0&&when<LAST)dataQ[when-104].push_back(c);
                if(FAST<LAST)dataQ[FAST-104].push_back(p);
            }'''.replace('HEIGHT',str(gate)).replace('ELEV',str(tall)).replace('DAY',str(col)).replace('FAST',str(fast)).replace('SPEED',str(horiz)).replace('LAST',str(n))
def exchangeF(k,N,M,sty,act,mask,rule):
    n,m,l,t,u=map(int,[N,M,sty,act,mask])
    need(k in 'HVEAB' and n<=178 and n>=108,'date')
    j='B' if k in 'HV'else k
    k0,mm,s,g=rb.viewQ(f'{j}_0_{n}_{m}_{l}_0')
    if k in 'HV':
        s=chan.inject(s,'    if(bc){','    if('+('vx'if k=='V'else 'hx')+'){')
        s=chan.inject(s,'    if(max(g+1,1137)*1000+4001*(stopAt-day)<1243000)return;', '')
    s=acceptQ(s,n,179,0)
    s=mx.overlay(s,[
        ('if(q!=N&&q!=B&&q!=R&&q!=L&&q!=S)continue;', 'req(q==N||q==B||q==R||q==S||q==D,"mode");'),
        ('int16_t keep[160]','int16_t keep[200]'),
        ('            b.high=0;', '            req(!b.high,"no supers");'),
        ('        if(z.date>=','        req(!z.a.ra,"audit");if(z.date>='.replace('z.a.ra','z.a.wr[0]')),
        ('            dataQ[t+1-105].push_back(p);',boothsF(n,rule)),
        ('{119,1128,1137,2023,1124}', '{137,1128,1210,2023,1132},\n    {119,1128,1137,2023,1124}')])
    # Do not make the receiver inherit the exact directional age from the sender.
    if t&1:
        need(l==0,'reserve bits')
        s=makeF(s,t)
        s=chan.inject(s,'b.refund&&(day<=24||b.refund!=12)','b.refund&&(b.refund!=12)')
    elif t&2:s=safeW(tiltL(s))
    s=strictF(hazardF(s,u),t&1)
    def emit(d):(d/'grid.arm').write_bytes(yearF())
    return k0,mm,s,g,emit
def priceF(spec):
    u,b=spec.split('-')
    return exchangeF(*u.split('_'),tuple(map(int,b.split('_'))))
if __name__=='__main__':
    for a in sys.argv[1:]:trailF(a,priceF)
~~~~~~

<a id="src-fzero-py"></a>
## fzero.py

[回到本节](README.md)

~~~~~~python
"""Closed zero is a boundary. Remainder half-cases round to the EVEN zero.
Do not let uncorrelated credit that includes the endpoint open a collision.
Run on K or on its certified continuation."""
from fretail import *
from fvelocity import limitF,newF
def zeroF(s,laws):
    c=chan.inject
    if laws&1:
        s=c(s,'    int lo=-down(dn),hi=down(up);',r'''    int lo=-down(dn),hi=down(up);
    if(a.d<=0)lo=max(lo,0);
    if(a.u<=0)hi=min(hi,0);''')
    if laws&2:
        s=c(s,'    int lo=-down(neg),hi=down(pos);',r'''    int lo=-down(neg),hi=down(pos);
    if(a.l<=0)lo=max(lo,0);
    if(a.r<=0)hi=min(hi,0);''')
    if laws&4:
        s=c(s,'if(!rock(x+i*d,y+1))a.drop[k]=i;',r'''if(!rock(x+i*d,y+1)&&!lip(x+i*d,y)){a.drop[k]=i;break;}''')
    if laws&8:
        # For this K board the ONLY load zone for the personal Refill
        # has g=1144 and side margins 8, check the hurtbox.
        s=c(s,'x>=157&&x<=179&&y>=97&&y<=122)a.charged=1;',r'''x>=157&&x<=179&&y>=99&&y<=(a.leg?122:117))a.charged=1;''')
    return s
def cash0F(spec):
    la,x,form=spec.split('/',2)
    def direct(s,r):
        return termsF(zeroF(s,int(la)),r,int(x),True)
    return FunctionType(cashF.__code__,dict(cashF.__globals__,curveF=direct),'zero')(form,*form.split('~'))
def zeroK(spec):
    la,c,txt=spec.split('/',2)
    def lens(s,r):
        p=limitF(s,r,int(c))if int(c)else s
        return zeroF(p,int(la))
    return newF(txt,lens=lens)
if __name__=='__main__':
    for u in sys.argv[1:]:(zeroK if 'panel6b/'in u else cash0F)(u)
~~~~~~

<a id="src-verify-foundry-py"></a>
## verify_foundry.py

[回到本节](README.md)

~~~~~~python
"""Offline validation only. With no arguments, regenerate and authenticate all
sealed questions, arithmetic, live-input checks and Lean obligations. --check
also reruns the traversal side of the certificates. See README and COSTS."""
from fcontrol import *
from ffare import *
from fcheck import logicF
from fpass import SAILS,AUD,COPPER,judgeF,paidG,pitF,launchF
from verify_rates import summaryF
def receiverF(mode):
    tests={}
    for table,checker in [(SAILS,paidG),(AUD,pitF),(COPPER,launchF)]:
        for k in table:
            tests[k]=judgeF(k,mode,checker)
            st=tests[k]['summary']
            need((st['terminal']==0)==(table[k][1]is None),'role')
    need(sum(t['summary']['terminal']==0 for t in tests.values())==13,'terminals')
    need(all(tests[k]['extra']['through']==192 for k in ('lowA4','lowB'))and
         tests['highB3']['extra']['through']==195,'C date')
    return tests
def archiveF():
    # The files hashed here are precisely the sealed files and executable
    # local models, including unused trial code, not volatile work/ cuts.
    allowed=('.md','.lean','.py','.json','.log','.cpp','.cc','.hpp','.txt')
    code=[p for p in FD.iterdir()if p.is_file()and p.suffix in allowed and p.name!='certificate.json']
    local=[p for p in FS.rglob('*')if p.is_file()]
    return {p.relative_to(FD).as_posix():sh(p)for p in sorted(code+local)}
def verifyF(mode):
    dest=FD/'certificate.json'
    write=mode=='write'
    need(not write or not dest.exists(),'frozen')
    mask='check'if mode=='check'else'read'
    rel=priorF();motion=wholeF(mask)
    base=summaryF(mask)
    print('direct clocks',motion['relay']['dates'],motion['north']['outlets'],flush=True)
    dollars=untilF(mask,BOOK)
    need(sum(v['arcs']for v in dollars.values())==9876117149 and
         dollars['wing0b']['terminal']==257399 and dollars['east0b']['terminal']==234848,'chronology')
    b0=receiverF(mask)
    print('windows',sum(q['summary']['Cleared']for q in b0.values()),flush=True)
    cal=dict(clock=programClockF(),layout=geometryF(),rise=heightF(),turn=returnsF(),cases=tiersF())
    pr=logicF(False)
    need(len(pr)==22,'claims')
    example=digestControlF()
    keep(FD/'checkpoints.json',example,(write or mode=='preview')and not(FD/'checkpoints.json').exists())
    tests={w:brokenF(w,mask)for w in ('packet','slip')}
    z=menuF();total=totalF(z)
    gen=archiveF()
    heritage={k:sh(P/k/'certificate.json')for k in ('windlass8','quarry6','portico6','vault6','chicane6c','arcade6',
         'wash6b','lamina','sluice6','tunnel6a','ramp8','tidelock','flume','flintlock')}
    need(rel['bill']==total['prior']and base['baseline']==heritage['windlass8'],'antecedent')
    r=dict(parents=heritage,conditions=cal,monitor=z,contracts=base,passage=dollars,static=b0,
          motion=motion,claims=pr,rejections=tests,files=gen,gameAdvanced=False,**total)
    if mode!='preview':keep(dest,r,write)
    return r
if __name__=='__main__':
    need(sys.argv[1:]in ([],['--preview'],['--check'],['--write']),'options')
    mode=sys.argv[1][2:]if len(sys.argv)==2 else'read'
    r=verifyF(mode)
    print('preview'if mode=='preview'else sh(FD/'certificate.json'),r['bill'])
~~~~~~

<a id="src-verify-rates-py"></a>
## verify_rates.py

[回到本节](README.md)

~~~~~~python
"""A comparison that changes only how intermediate packets are joined.
The supplied costs are untrusted, in contrast to timed measurements in game."""
from frate import *
def pairF(k):
    u,v=('plain'+k,'temp'+k)
    wave,rock=read(FS/(u+'-rates.json')),read(FS/(v+'-rates.json'))
    seq=lambda w:np.frombuffer(gzip.decompress((FS/(w+'.bids.gz')).read_bytes()),np.uint8)
    a,b=seq(u),seq(v)
    need(wave['formula'].split('/')[0]==rock['formula'].split('/')[0] and wave['grid']==rock['grid'] and wave['sales']==rock['sales'],'different purchases')
    n,m,l,g=timedF(COST[u]);n2,m2,r,g2=timedF(COST[v])
    def disarm(s):
        return between(s,'    [[maybe_unused]] int channel=max<int>(a.r,a.wr[0]);','    if(day<=6)key|=','')
    need((n,m,g,disarm(l))==(n2,m2,g2,disarm(r)),'outside key')
    need(wave['issued']==rock['issued']==len(a)==len(b) and all(b>=a),'observed pointwise order')
    d=np.bincount(b.astype(int)-a)
    return dict(same_kernel=digestH(disarm(l).encode()),supply=len(a),ceiling=n,delta=d.tolist(),
                renewed=int((b>a).sum()),removed=int(((b==n+1)&(a<=n)).sum()),
                one=[wave['failures'],wave['arcs'],wave['costly']],two=[rock['failures'],rock['arcs'],rock['costly']])
def summaryF(mode):
    if mode=='check':reyearF('check')
    else:reyearF('read')
    keepers={k:printF(k,'check'if mode=='check'else'read')for k in COST}
    false=falseF('tempH','check'if mode=='check'else'read')
    table={k:pairF(k)for k in 'HV'}
    r=dict(baseline=sh(WI/'certificate.json'),year=reyearF('read'),probes=keepers,test=false,comparison=table)
    need(r['baseline']=='7816f4eb7f17c7b030e9d77c665e667c21fc373852c1a45d8aac433e21cd7a52','baseline')
    if mode=='write':need(not(FS/'comparison.json').exists(),'fresh')
    ret=stampF('comparison',r,mode)
    for k,z in table.items():print(k,z['supply'],z['one'][:2],z['two'][:2],z['delta'])
    print('signed comparison',sh(FS/'comparison.json'))
    return ret
if __name__=='__main__':summaryF(sys.argv[1]if len(sys.argv)>1 else'read')
~~~~~~
