import Init
set_option maxHeartbeats 8000000
namespace Vane

/- Select the first point of the LAST uninterrupted suffix in a band.
 No assumption on the number of times the lead has come and gone. -/
inductive Chain {X : Type} (edge : X → X → Prop) : X → X → Prop where
  | zero {x} : Chain edge x x
  | more {x y z} : Chain edge x y → edge y z → Chain edge x z

theorem endBand {X : Type} {edge : X → X → Prop} {good : X → Prop}
    (s : X) (start : ¬good s) {t : X} (path : Chain edge s t) (endok : good t) :
    ∃ p q, Chain edge s p ∧ ¬good p ∧ edge p q ∧ good q ∧
      Chain (fun x y => edge x y ∧ good x ∧ good y) q t := by
  induction path with
  | zero => exact False.elim (start endok)
  | @more b c lead step ih =>
    by_cases h : good b
    · obtain ⟨p,q,l,r,e,g,f⟩ := ih h
      exact ⟨p,q,l,r,e,g,.more f ⟨step,h,endok⟩⟩
    · exact ⟨b,c,lead,h,step,endok,.zero⟩

theorem propagate {X B : Type} {edge : X → X → Prop} {advance : B → B → Prop}
    {hold : X → B → Prop}
    (onestep : ∀ x y b, edge x y → hold x b → ∃ t, advance b t ∧ hold y t)
    {x y b} (init : hold x b) (p : Chain edge x y) :
    ∃ t, Chain advance b t ∧ hold y t := by
  induction p with
  | zero => exact ⟨b,.zero,init⟩
  | more _ e ih =>
    obtain ⟨r,t,g⟩ := ih
    obtain ⟨z,u,v⟩ := onestep _ _ _ e g
    exact ⟨z,.more t u,v⟩

theorem cross (f q : Nat) (old : 45 < f) (new : q ≤ 45) (move : f ≤ q + 7) :
    39 ≤ q ∧ q ≤ 45 := by omega

theorem days (i : Nat) (l : 39≤i) (u : i≤66) :
    (39≤i ∧ i≤41) ∨ (42≤i ∧ i≤44) ∨ (45≤i ∧ i≤47) ∨
    (48≤i ∧ i≤51) ∨ (52≤i ∧ i≤56) ∨ (57≤i ∧ i≤66) := by omega

theorem writeDays (d j : Nat) (j0 : j≤3) (door : d+j≤80) : d≤80 ∧ d+j≤80 := by omega
theorem fourReads (f y : Nat) (a : y≤5) (b : 1000*f≤1000*y+4*4001+1000+3000) :
    f≤25 := by omega

theorem activation (r j : Nat) (h : 0<r) (a : r+j≤10) : j≤9 := by omega
theorem maxGrant (j h : Nat) (a : j≤9) (contact : h≤482000+4001*j) :
    h≤518010 := by omega
theorem throttle (j h : Nat) (a : 1≤j) (board : h≤481000+5000+4001*(j-1)) :
    h≤482000+4001*j := by omega
theorem stillValid (g j r : Nat) (s : 1000*g≤482000+4001*j)
    (u : r+j≤10) : 1000*g≤482000+(10-r)*4001 := by omega

theorem narrow (u v : Nat) (p : 530≤v) (h : v≤u+6) : 523≤u := by omega
theorem offWall (x d : Int) (o : x=932) (r : x+d<932) : d<0 := by omega
theorem eastReset (vx : Int) (c : vx<0) :
    ¬(vx=130 ∨ vx=0) := by omega

theorem loan (f goal carry u w before : Int)
    (h : 3600*(f-goal) ≤ before+u+w+1800)
    (low : goal≤5) (cap : before+1800≤carry) :
    carry+u+w ≥ 3600*(f-5) := by omega
theorem nudge (d : Nat) (h : d≤8) : d+5<24 := by omega
theorem nudgeTimer (x : Int) (h : x≤908+7+8+5) : x<932 := by omega
theorem highTag (n e : Nat) (h : e≤3)
    (reach : 547000 ≤ 518010+3201*n+3201*(e+1)) : 6≤n := by omega
theorem lowTag (n e : Nat) (h : e≤3)
    (reach : 547000 ≤ 518010+3201*n+2001*(e+1)) : 7≤n := by omega

theorem costHigh (u n : Nat) (e : 6≤n) (b : u+12*(n+1) ≤ 9001/n) :
    u≤1416 := by
  have q := Nat.div_le_div_left e (show 0<6 by decide) (a:=9001)
  omega
theorem costKick (u n : Nat) (e : 7≤n) (b : u+12*(n+1) ≤ 9001/n+240) :
    u≤1429 := by
  have q := Nat.div_le_div_left e (show 0<7 by decide) (a:=9001)
  omega

theorem twoPrices (v m k : Nat) (p : v ≤ m) (q : v ≤ k) : v ≤ min m k := by omega
theorem arms (v p q : Nat) (x : v≤p ∨ v≤q) : v≤max p q := by omega
theorem blockedZero (v : Nat) (q : v=0) : v≤1336 := by omega
theorem neutral (x y : Int) (p : x=0 ∧ (y=1 ∨ y= -1)) : x≠y := by omega
theorem rebill (a b c d : Nat) (a0 : 7≤a) (b0 : 7≤b)
    (c0 : 111≤c) (d0 : a+b+c≤d+2) : 123≤d := by omega

theorem joint (p d : Nat) (prior : 75≤p) (alone : 73≤d)
    (first : p≤76 → 78≤d) (second : 77≤p → p≤80 → 76≤d) : 233≤p+d+80 := by
  omega
theorem branch (p d : Nat) (paid : 113≤d)
    (bound : 122≤p ∨ 123≤p ∨ 233≤p+d) : 233≤p+d := by omega
theorem lead (a b c : Nat) (h : 394≤a) (g : 233≤b) (s : 134≤c) :
    761≤a+b+c := by omega
theorem mid (a b : Nat) (h : 761≤a) (s : 854≤b) : 1615≤a+b := by omega
theorem total (a b : Nat) (h : 1615≤a) (s : 882≤b ∨ 950≤b) : 2497≤a+b := by omega
theorem western (a b : Nat) (h : 1615≤a) (s : 950≤b) : 2565≤a+b := by omega
theorem allCosts (t : Nat) (h : t≤2886 → 2497≤t) : 42449≤t*17 := by omega
theorem openness : 2887-2497=390 ∧ 2497*17=42449 ∧ 2565*17=43605 := by decide

#print axioms endBand
#print axioms propagate
#print axioms cross
#print axioms days
#print axioms writeDays
#print axioms fourReads
#print axioms activation
#print axioms maxGrant
#print axioms throttle
#print axioms stillValid
#print axioms narrow
#print axioms offWall
#print axioms eastReset
#print axioms loan
#print axioms nudge
#print axioms nudgeTimer
#print axioms highTag
#print axioms lowTag
#print axioms costHigh
#print axioms costKick
#print axioms twoPrices
#print axioms arms
#print axioms blockedZero
#print axioms neutral
#print axioms rebill
#print axioms joint
#print axioms branch
#print axioms lead
#print axioms mid
#print axioms total
#print axioms western
#print axioms allCosts
#print axioms openness
end Vane
