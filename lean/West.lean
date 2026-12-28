import Chapter
import Gantry

/- The 22-state calendar here is for room 9b. No test about possession
   of a moving-platform pointer in room 9 is imported from Gantry.
   The history-to-ledger interpretation remains an explicit hypothesis. -/
namespace West

theorem cap :
    ((List.range 22).all fun k => decide (Gantry.day49.getD k 0 = 2063000)) = true :=
  by decide

theorem last {n k h : Nat} (motion : Gantry.Can true n k h)
    (code : k < 22) (ceiling : h ≤ 2063000) : 30 ≤ n := by
  have equal : Gantry.day49.getD k 0 = 2063000 :=
    of_decide_eq_true (List.all_eq_true.mp cap k (List.mem_range.mpr code))
  have fit : h ≤ Gantry.day49.getD k 0 := by omega
  exact Gantry.exclude Gantry.westEdges motion code fit (n:=29) (by decide)
      Gantry.westday49Rows

/- Each constructor pays a disjoint prefix ending upon first admission
   to 10. Durations are inequalities; no route need attain the minimum. -/
inductive Gate : Nat → Prop where
  | direct {d n k h g : Nat} (early : 69 ≤ d)
      (motion : Gantry.Can true n k h) (code : k < 22)
      (ceiling : h ≤ 2063000) (spent : d + n + 2*40 ≤ g) : Gate g
  | reset {d n g : Nat} (early : 69 ≤ d)
      (height : 2187000 ≤ 2162000 + 4001*n)
      (spent : d + (28-2+n) + 2*40 ≤ g) : Gate g
  | viaLower {g : Nat} (spent : 4*37+(12-2)+(20+12-2) ≤ g) : Gate g
  | viaUpper {g : Nat} (spent : (40+69-2)+3*37 ≤ g) : Gate g
  | other {g : Nat} (spent : 5*37 ≤ g) : Gate g

theorem first {g : Nat} (p : Gate g) : 179 ≤ g := by
  cases p with
  | direct early motion code ceiling spent =>
    have bound := last motion code ceiling
    omega
  | reset early height spent =>
    have bound := Gantry.reset _ height
    omega
  | viaLower spent => omega
  | viaUpper spent => omega
  | other spent => omega

/- What remains after paying FIRST WEST. Later eastward transfer, early
   Z, a repeated Z, flight, and pre-flight cancellation remain distinct. -/
def rests : List Nat :=
  let ordinary := 121+174
  let early := min 135 (121+185) + Chapter.afterZ
  let detour := min (Chapter.waitCost+3*37) (min (37+2*37+7*37+18) (37+Chapter.after12))
  let late := 179+2*37+min (Chapter.waitCost+7*37) (Chapter.afterZ+71+2*37+47)
  [ordinary+179+Chapter.after12, ordinary+3*37+Chapter.afterZ+detour, ordinary+late,
   early+179+Chapter.after12, early+37+Chapter.afterZ+detour, early+late,
   early+Chapter.waitCost+225+18]

theorem separate : rests.map (fun r => 163+r) = Chapter.fees .west := by decide
theorem prices : rests.map (fun r => 179+r) =
    [1005,1186,1132,1058,1165,1185,1048] := by decide
theorem remaining {r : Nat} (h : r ∈ rests) : 826 ≤ r := by
  have all : (rests.all fun v => decide (826 ≤ v)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp all r h)

def Invoice (t : Nat) : Prop :=
  ∃ p m v g r, Chapter.Prefix p ∧ Chapter.Journey v m ∧ (v = 56 ∨ v = 86) ∧
    Gate g ∧ r ∈ rests ∧ p+m+g+r ≤ t

theorem price {t : Nat} (h : Invoice t) : 2726 ≤ t := by
  obtain ⟨p,m,v,g,r,head,road,stop,fork,tail,paid⟩ := h
  have a := Chapter.early head
  have b := Chapter.through road stop
  have c := first fork
  have d := remaining tail
  omega

theorem westFirst (west : Nat → Prop)
    (coverage : ∀ t, west t → t ≤ 2886 → Invoice t)
    {t : Nat} (w : west t) : 2726 ≤ t := by
  by_cases tries : t ≤ 2886
  · exact price (coverage t w tries)
  omega

theorem clocks : 2726*17=46342 ∧ 2726-2710=16 ∧ 2887-2726=161 := by decide

#print axioms cap
#print axioms last
#print axioms first
#print axioms separate
#print axioms prices
#print axioms remaining
#print axioms price
#print axioms westFirst
#print axioms clocks
end West
