import Plumb

namespace Span

-- Prices are read down one candidate history, not across all stamps of a day.
-- The youngest pass is outside. Each pass uses the preceding (not its own)
-- page as input; a missing entry in the proposed page costs horizon + 1.
def Seen (h : Nat) (prices : List Nat) := ∀ q ∈ prices, q ≤ h

inductive Pages (t : Nat) : Nat → List Nat → Prop where
  | start (h) : Pages t h []
  | next {u h old fresh} (parent : Pages t u old)
      (le : h ≤ u)
      (audit : t ≤ h → Seen h old → ∃ m, Plumb.Printed t m fresh) :
      Pages t h fresh

theorem valid {t h prices} (r : Pages t h prices) (due : t ≤ h) :
    Seen t prices := by
  induction r with
  | start => simp [Seen]
  | next _ le audit ih =>
    have past := ih (Nat.le_trans due le)
    obtain ⟨_,seen⟩ := audit due (fun x mem => Nat.le_trans (past x mem) due)
    exact (Plumb.paid seen).2

theorem blank {t h prices} (r : Pages t h prices) (due : t ≤ h) :
    h+1 ∉ prices := by
  intro inside
  have := valid r due _ inside
  omega

def NoAlarm (h t : Nat) : Prop :=
  ∃ (u : Nat) (xs : List Nat) (warnings : Nat), Pages t u xs ∧ h ≤ u ∧
    (t ≤ h → Seen h xs → 0 < warnings) ∧ warnings = 0

theorem direct {h t} (proof : NoAlarm h t) : h+1 ≤ t := by
  obtain ⟨u,xs,a,r,shrink,cover,zero⟩ := proof
  by_cases small : t ≤ h
  · have past := valid r (Nat.le_trans small shrink)
    have bad := cover small (fun x mem => Nat.le_trans (past x mem) small)
    omega
  omega

-- Use sixtieths of a pixel, rounded upwards. Only upper bounds are
-- needed while the character is still moving left.
def due : Nat → Int
  | 0 => 0
  | n+1 => due n + (118 - 11*((n:Int)+1))

inductive Coast : Nat → Int → Int → Prop where
  | start {x v : Int} (place : x ≤ 64*60+30) (kick : v ≤ -119) : Coast 0 x v
  | next {i : Nat} {x v y w : Int} (past : Coast i x v)
      (steer : w ≤ v+11 ∨ w ≤ -130)
      (drift : y ≤ x+w+1) : Coast (i+1) y w

theorem velocity {i x v} (s : Coast i x v) :
    v ≤ -119+11*(i:Int) ∧ x+due i ≤ 64*60+30 := by
  induction s with
  | start place kick => simp only [due]; omega
  | next past steer drift ih =>
    rw [due]
    omega

theorem collide {x v} (s : Coast 8 x v) (stamp : 58*60-30 ≤ x) : False := by
  have := velocity s
  have sum : due 8 = 548 := by decide
  omega

-- A feasible history meeting these two covers must cost at least 172.
-- The coupon itself allows 171. Its velocity projection does not.
structure Both (t : Nat) : Prop where
  first : NoAlarm 170 t
  second : t = 171 → ∃ x v, Coast 8 x v ∧ 58*60-30 ≤ x

theorem narrow {t} (s : Both t) : 172 ≤ t := by
  have short := direct s.first
  by_cases t171 : t=171
  · obtain ⟨x,v,path,gate⟩ := s.second t171
    exact False.elim (collide path gate)
  omega

theorem dry {h t k : Nat} (old : 46 ≤ k) (cut : h ≤ 178)
    (used : t+1+k ≤ h) : t ≤ 131 ∧ t < 150 := by omega

-- d is the certified lower cost of a single dry traversal, not a lap time.
inductive Crossing (d b : Nat) : Prop where
  | plain {t} (body : NoAlarm (d-1) t) (pay : t+40 ≤ b)
  | ribbon {t} (limit : d ≤ 172) (body : Both t) (pay : t+40 ≤ b)
  | revisit (choice : Plumb.Visit d b)

theorem cross {d b} (h : Crossing d b) : min (d+40) 219 ≤ b := by
  cases h with
  | plain body pay => have := direct body; omega
  | ribbon limit body pay => have := narrow body; omega
  | revisit choice => exact Plumb.visit choice

theorem combined {d g b} (gate : g ∈ Chapter.gateFees) (h : Crossing d b) :
    209+min (d+40) 219 ≤ g+b := by
  have x := cross h
  have y := Chapter.gate gate
  change 419 ≤ g+210 at y
  omega

def East (d : Nat) := 209+min (d+40) 219

def east (d : Nat) := Fret.split (East d) (Chapter.priorZ .east)

theorem seven (d : Nat) (a : d ≤ 179) :
    east d = [d+783,d+961,d+907,1135,1239,1259,1122] := by
  have e : East d = 209+(d+40) := by unfold East; omega
  unfold east
  rw [e]
  simp only [Fret.split, Chapter.priorZ, Chapter.afterZ, Chapter.waitCost,
             List.cons.injEq, and_true]
  omega

theorem eastMin {b d : Nat} (cut : d ≤ 179)
    (post : Fret.Delivery (East d) (Chapter.priorZ .east) b) : d+783 ≤ b := by
  obtain ⟨x,h,le⟩ := Fret.invoice post
  change x ∈ east d at h
  rw [seven d cut] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  omega

inductive Tail (d : Nat) : Chapter.First → Nat → Prop
  | dryArm {b} (e : Fret.Delivery (East d) (Chapter.priorZ .east) b) : Tail d .east b
  | oldWest {b} (w : Fret.Tail .west b) : Tail d .west b

def Bill (room : Nat → Prop) (d : Nat) (f : Chapter.First) (t : Nat) : Prop :=
  ∃ p m v b, Weir.Prefix room p ∧ Chapter.Journey v m ∧ (v=56 ∨ v=86) ∧
    Tail d f b ∧ p+m+b ≤ t

def rate (d : Nat) : Chapter.First → Nat
  | .east => d+783
  | .west => 1008

theorem total {f : Chapter.First} {room : Nat → Prop} {fee d t : Nat}
    (floor : ∀ {e}, room e → fee ≤ e) (cut : d ≤ 179) (h : Bill room d f t) :
    1495+fee+rate d f ≤ t := by
  obtain ⟨p,m,v,b,start,journey,finish,tail,spent⟩ := h
  have x := Weir.firstK floor start
  have y := Chapter.through journey finish
  cases tail with
  | dryArm e => have z := eastMin cut e; simp only [rate]; omega
  | oldWest w =>
    have z := Fret.suffix w
    change 1008 ≤ _ at z
    simp only [rate]
    omega

theorem secondary {f : Chapter.First} {t d : Nat} (cut : d ≤ 179)
    (h : Bill (fun e => 235 ≤ e) d f t) : 2513+d ≤ t := by
  have r := total (fee:=235) (fun x => x) cut h
  cases f <;> simp only [rate] at r <;> omega

theorem viaWest {t d : Nat} (cut : d ≤ 179) (h : Bill Sill.Passage d .west t) :
    2739 ≤ t := total Sill.handoff cut h

theorem chapter (feasible : Nat → Prop) {d : Nat} (cut : d ≤ 179)
    (covers : ∀ t, feasible t → t ≤ 2886 → ∃ f, Bill Sill.Passage d f t)
    {t : Nat} (w : feasible t) : 2514+d ≤ t := by
  by_cases small : t ≤ 2886
  · obtain ⟨f,h⟩ := covers t w small
    have q := total Sill.handoff cut h
    cases f <;> simp only [rate] at q <;> omega
  omega

theorem current (feasible : Nat → Prop)
    (covers : ∀ t, feasible t → t ≤ 2886 → ∃ f, Bill Sill.Passage 172 f t)
    {t : Nat} (w : feasible t) : 2686 ≤ t :=
  chapter feasible (d:=172) (by decide) covers w

theorem times : 2686*17=45662 ∧ 2739*17=46563 ∧ 2887-2686=201 := by decide

#print axioms valid
#print axioms blank
#print axioms direct
#print axioms velocity
#print axioms collide
#print axioms narrow
#print axioms dry
#print axioms cross
#print axioms combined
#print axioms seven
#print axioms eastMin
#print axioms total
#print axioms secondary
#print axioms viaWest
#print axioms chapter
#print axioms current
#print axioms times
end Span
