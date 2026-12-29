import Fret

namespace Weir

-- At q one can still start the 75-label cover of K6. The choice of
-- column, velocity, dash age etc. is part of eligible, not just height.
structure Corridor where
  y : Nat → Nat
  eligible : Nat → Prop
  k : Nat
  gate : Nat
  stay : ∀ i, k ≤ i → i ≤ gate → 117 ≤ y i

theorem rounded {j b : Nat} (bound : b < 3600 * 122) (step : 3600*j ≤ b) :
    j ≤ 121 := by omega

-- From either vertical age the last directed update plus the
-- first normal update brings the avatar to the plate or within 7 px.
theorem crash {age y x b : Nat} (early : age ≤ 2) (start : 117 ≤ y)
    (zone : 388 ≤ x ∧ x ≤ 396)
    (drop : y + 4*(11-age) + 3*3 ≤ b) :
    160 ≤ b ∧ 385+3 ≤ x ∧ x+3 ≤ 399 := by omega

inductive Reading (p : Corridor) : Prop where
  | coast (before : p.k+1 ≤ p.gate) {b : Nat} (margin : b < 3600*122)
      (move : 3600*p.y (p.k+1) ≤ b)
      (basis : 117 ≤ p.y (p.k+1) → p.y (p.k+1) ≤ 121 → p.eligible (p.k+1))
  | grace (before : p.k+2 ≤ p.gate) (near : p.y p.k ≤ 118)
      (jump : p.y (p.k+1) < p.y p.k)
      (continued : p.y (p.k+2) < p.y (p.k+1) ∨
        (p.y (p.k+2) = p.y (p.k+1) ∧
         (p.y (p.k+2) = 117 → p.eligible (p.k+2))))
  | down {age x b : Nat} (early : age ≤ 2) (start : 117 ≤ p.y p.k)
      (zone : 388 ≤ x ∧ x ≤ 396)
      (drop : p.y p.k + 4*(11-age) + 3*3 ≤ b)
      (alive : 385+3 ≤ x → x+3 ≤ 399 → b < 160)

theorem shift {p : Corridor} (w : Reading p) :
    ∃ i, p.k < i ∧ i ≤ p.gate ∧ p.eligible i := by
  cases w with
  | coast before margin move basis =>
    exact ⟨_,Nat.lt_succ_self _,before,
      basis (p.stay _ (Nat.le_succ _) before) (rounded margin move)⟩
  | grace before near jump continued =>
    have band := p.stay (p.k+2) (by omega) before
    rcases continued with again | ⟨stopped,ok⟩
    · omega
    · exact ⟨p.k+2,by omega,before,ok (by omega)⟩
  | down early start zone drop alive =>
    obtain ⟨g,l,r⟩ := crash early start zone drop
    exact False.elim (Nat.not_lt.mpr g (alive l r))

-- k is the last actual downcrossing. last is at least its date,
-- and also at least any later eligible payment date in this corridor.
def Sale (n last : Nat) : Prop :=
  ∃ p : Corridor, n ≤ p.k ∧ p.k ≤ last ∧ (p.k = n → Reading p) ∧
    ∀ i, p.k < i → i ≤ p.gate → p.eligible i → i ≤ last

theorem delayed {n last : Nat} (s : Sale n last) : n+1 ≤ last := by
  obtain ⟨p,domain,paid,first,late⟩ := s
  by_cases h : p.k = n
  · obtain ⟨i,lt,cap,ok⟩ := shift (first h)
    have a := late i lt cap ok
    omega
  omega

inductive Join (t : Nat) : Prop where
  | upper {j : Nat} (s : Sale 122 j) (fee : 157+40+j ≤ t)
  | other {j : Nat} (s : Sale 126 j) (fee : 153+40+j ≤ t)
  | broad (fee : 153+170 ≤ t)

theorem price {t : Nat} (h : Join t) : 320 ≤ t := by
  cases h with
  | upper s fee => have := delayed s; omega
  | other s fee => have := delayed s; omega
  | broad fee => omega

def Prefix (room : Nat → Prop) (p : Nat) : Prop :=
  ∃ (a b c d e h j : Nat) (m : Bool), Relay.Start a m ∧ Relay.Second m e d b ∧
    Relay.Third m e d b c ∧ room h ∧ Join j ∧ a+b+c+h+j ≤ p

theorem firstK {room : Nat → Prop} {fee p : Nat}
    (floor : ∀ {e}, room e → fee ≤ e) (h : Prefix room p) : 720 + fee ≤ p := by
  obtain ⟨a,b,c,d,e,h,j,m,x,y,z,edge,pair,spent⟩ := h
  have four := Relay.first4 x y z
  have bound := floor edge
  have bought := price pair
  omega

def Bill (room : Nat → Prop) (f : Chapter.First) (t : Nat) : Prop :=
  ∃ p m v b, Prefix room p ∧ Chapter.Journey v m ∧ (v=56 ∨ v=86) ∧
    Fret.Tail f b ∧ p+m+b ≤ t

theorem total {f : Chapter.First} {room : Nat → Prop} {fee t : Nat}
    (floor : ∀ {e}, room e → fee ≤ e) (h : Bill room f t) :
    1495 + fee + Fret.rate f ≤ t := by
  obtain ⟨p,m,v,b,start,journey,finish,tail,spent⟩ := h
  have x := firstK floor start
  have y := Chapter.through journey finish
  have z := Fret.suffix tail
  omega

theorem secondary {f : Chapter.First} {t : Nat} (h : Bill (fun e => 235 ≤ e) f t) :
    2683 ≤ t := by
  have r := total (fee:=235) (fun x => x) h
  cases f <;> simp [Fret.rate] at * <;> omega

theorem viaWest {t : Nat} (h : Bill Sill.Passage .west t) : 2739 ≤ t := total Sill.handoff h

theorem chapter (feasible : Nat → Prop)
    (covers : ∀ t, feasible t → t ≤ 2886 → ∃ f, Bill Sill.Passage f t)
    {t : Nat} (w : feasible t) : 2684 ≤ t := by
  by_cases small : t ≤ 2886
  · obtain ⟨f,h⟩ := covers t w small
    have q := total Sill.handoff h
    cases f <;> simp [Fret.rate] at q <;> omega
  omega

theorem times : 2684*17=45628 ∧ 2739*17=46563 ∧ 2887-2684=203 := by decide

#print axioms rounded
#print axioms crash
#print axioms shift
#print axioms delayed
#print axioms price
#print axioms firstK
#print axioms total
#print axioms secondary
#print axioms viaWest
#print axioms chapter
#print axioms times
end Weir
