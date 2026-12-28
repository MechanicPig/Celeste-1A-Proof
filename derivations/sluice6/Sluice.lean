import Init
namespace Sluice

-- A symbolic cut and four opposing credits at a common instant.
-- vx/vy are endpoints after clipping in the observation domain,
-- not equality tests on the simulator's displayed coordinates.
structure Section where
  symbol : Nat
  wall : Bool
  r : Int
  l : Int
  u : Int
  d : Int
  a : Int
  b : Int
  c : Int
  e : Int
  leg : Bool
  small : Bool

structure Finger where
  symbol : Nat
  wall : Bool
  x : Int
  y : Int
  i : Int
  j : Int
  tall : Bool

def sees (p : Section) (q : Finger) : Prop :=
  p.symbol = q.symbol ∧ p.wall = q.wall ∧
  (-p.l ≤ q.x ∧ q.x ≤ p.r) ∧ (-p.d ≤ q.y ∧ q.y ≤ p.u) ∧
  (3600-p.b ≤ q.i ∧ q.i ≤ p.a) ∧ (3600-p.e ≤ q.j ∧ q.j ≤ p.c) ∧
  (if q.tall then p.leg else p.small) = true

def across (p w : Section) : Prop :=
  p.symbol = w.symbol ∧ p.wall = w.wall ∧
  (p.leg && w.leg || p.small && w.small) = true ∧
  0 ≤ p.r+w.l ∧ 0 ≤ p.l+w.r ∧ 0 ≤ p.u+w.d ∧ 0 ≤ p.d+w.u ∧
  3600 ≤ p.a+w.b ∧ 3600 ≤ p.b+w.a ∧ 3600 ≤ p.c+w.e ∧ 3600 ≤ p.e+w.c

theorem needed {p w : Section} {q : Finger}
    (l : sees p q) (r : sees w q) : across p w := by
  unfold sees at l r; unfold across
  rcases l with ⟨a,b,⟨x,y⟩,⟨z,u⟩,⟨i,j⟩,⟨s,t⟩,f⟩
  rcases r with ⟨aa,bb,⟨xx,yy⟩,⟨zz,uu⟩,⟨ii,jj⟩,⟨ss,tt⟩,ff⟩
  refine ⟨a.trans aa.symm,b.trans bb.symm,?_,?_⟩
  · cases h : q.tall <;> simp [h] at f ff <;> simp [f,ff]
  · omega

-- Per-slice induction starts with *all* productive old boxes, not a
-- canonical representative. An overlap condition is never sufficient.
theorem bridge {X : Type} (prev cut allowed : X → Prop) (edge : X → X → Prop)
    (earlier : ∀ x, prev x → ∃ y, edge x y ∧ cut y)
    (later : ∀ y, cut y → allowed y)
    (reject : ∀ x y, edge x y → allowed y → ¬ prev x) :
    ∀ x, ¬prev x := by
  intro x a
  obtain ⟨y,w,u⟩ := earlier x a
  exact reject x y w (later y u) a

theorem splice {X : Type} {n : Nat} (trajectory : Nat → X)
    (ok : Nat → X → Prop) (endOK : ok n (trajectory n))
    (back : ∀ i, i < n → ok (i+1) (trajectory (i+1)) → ok i (trajectory i)) :
    ok 0 (trajectory 0) := by
  have all : ∀ k, k ≤ n → ok (n-k) (trajectory (n-k)) := by
    intro k
    induction k with
    | zero => simpa using fun _ : 0 ≤ n => endOK
    | succ k ih =>
      intro a
      apply back (n-(k+1)) (by omega)
      rw [show n-(k+1)+1=n-k by omega]
      exact ih (by omega)
  simpa using all n (Nat.le_refl _)

theorem wall (x e d : Int) (u : 1300 ≤ x) (a : 0 ≤ e ∧ e ≤ 2)
    (v : d ≤ 308) : 976 ≤ x-e-d-5-8 := by omega

theorem slide (i b n x endx : Int)
    (p : x+b < 1668) (q : x+n < 1664)
    (t : endx ≤ x+b ∨ (endx ≤ x+n+4 ∧ 1 ≤ i)) :
    endx < 1668 := by omega

theorem aperture (x top low : Int) (a : x ≤ 1638)
    (b : top ≤ x+5) (c : low ≤ max 1620 top) : low < 1644 := by omega
theorem overhead (n r g : Int) (hx : 0 ≤ n ∧ n ≤ 6) (hr : 0 ≤ r ∧ r ≤ n)
    (h : g ≤ 1123+5*r) : g+3 < 1157 := by omega
theorem reenter (door foot : Int) (a : 38 ≤ foot) (b : 3*40 ≤ door) :
    157 ≤ foot + door + 1 - 2 := by omega
theorem coldExit (door foot : Int) (a : 47 ≤ foot) (b : 3*37 ≤ door) :
    157 ≤ foot + door + 1 - 2 := by omega

-- A date is not a choice of an extremal X or a phase on the other date.
theorem fall5 (y m k : Int) (n : 0 ≤ k ∧ k ≤ m)
    (j : min y 1221 - 5*k ≤ 1123) (b : m ≤ 14) :
    y ≤ 1123+5*m := by omega
theorem row5 (y h : Int) (u : y ≤ 1123+5*h) (s : h ≤ 9) :
    y ≤ 1168 := by omega
theorem grant (u n : Nat) :
    1201^2*(u+41*n)*100 ≤ 148*1000^2*(u+41*n) := by omega

-- The n=8 or 9 plain arrival. If the floor-edge slide was used
-- it costs a nonempty further day; charging its 4 twice is not allowed.
theorem noCast (speed : Nat → Nat)
    (bound : ∀ i, 1 ≤ i → i ≤ 9 → speed i ≤ 329-4*i) :
    speed 1 + speed 2 + speed 3 + speed 4 + speed 5 + speed 6 +
    speed 7 + speed 8 + speed 9 ≤ 2781 := by
  have a := bound 1 (by decide) (by decide)
  have b := bound 2 (by decide) (by decide)
  have c := bound 3 (by decide) (by decide)
  have d := bound 4 (by decide) (by decide)
  have e := bound 5 (by decide) (by decide)
  have f := bound 6 (by decide) (by decide)
  have g := bound 7 (by decide) (by decide)
  have h := bound 8 (by decide) (by decide)
  have j := bound 9 (by decide) (by decide)
  omega
theorem corridorFacts :
    2*2781*1001 < 95*60000 ∧
    2*(2781-293)*1001 < 87*60000 ∧
    2*(329*8)*1001 < 95*60000 ∧
    2*(329*7)*1001 < 87*60000 ∧
    2*(370*7)*1001 < 87*60000 := by decide
theorem totalMotion (s total x : Int)
    (u : s ≤ 2781) (c : total ≤ s*1001) (q : 120000*x ≤ 2*total+60000) :
    x < 48 := by omega
theorem priorDay (s total x : Int)
    (u : s ≤ 2590) (c : total ≤ s*1001) (q : 120000*x ≤ 2*total+60000) :
    x < 44 := by omega
theorem freshDrop (s : Int) (wall : 1128 ≤ s) : 1123 < s-3 ∧ 1123 < s-1 := by omega
theorem age (n : Nat) (t : n ≤ 9) : n < 12 := by omega
theorem door (u left right : Int) (a : u ≤ 328)
    (x : left ≤ 1614) (m : (right-left-1)*60000 ≤ 1001*u) :
    max 1620 right ≤ 1620 := by omega
theorem wallClip (d h : Int)
    (w : d ≤ 2) (up : h ≤ 1638) : h+d+3+4 < 1648 := by omega

theorem tenNoCast (u : Nat → Nat)
    (bound : ∀ i, 1 ≤ i → i ≤ 10 → u i ≤ 300-4*i) :
    u 1 + u 2 + u 3 + u 4 + u 5 + u 6 + u 7 + u 8 + u 9 ≤ 2520 ∧
    u 1 + u 2 + u 3 + u 4 + u 5 + u 6 + u 7 + u 8 + u 9 + u 10 ≤ 2780 := by
  have a := bound 1 (by decide) (by decide)
  have b := bound 2 (by decide) (by decide)
  have c := bound 3 (by decide) (by decide)
  have d := bound 4 (by decide) (by decide)
  have e := bound 5 (by decide) (by decide)
  have f := bound 6 (by decide) (by decide)
  have g := bound 7 (by decide) (by decide)
  have h := bound 8 (by decide) (by decide)
  have i := bound 9 (by decide) (by decide)
  have j := bound 10 (by decide) (by decide)
  omega
theorem tenFacts :
    2*2780*1001 < 95*60000 ∧
    2*2520*1001 < 87*60000 ∧
    2*(300*9)*1001 < 95*60000 ∧
    2*(300*8)*1001 < 87*60000 ∧
    2*(341*8)*1001 < 95*60000 ∧
    2*(341*7)*1001 < 87*60000 := by decide
theorem slideTime (n i g : Int) (t : n ≤ 10)
    (atSlide : g ≥ 1127) (bound : g-(n-i)*3 ≤ 1123) : i ≤ 8 := by omega
theorem flatStart (ageNow available : Nat) (t : available ≤ 8)
    (h : ageNow ≤ 3) : ageNow + available < 12 := by omega
theorem price (cost : Nat) (br :
    117+40 ≤ cost ∨ 26+91+40 ≤ cost ∨ 25+26+66+40 ≤ cost ∨
    104+40+26 ≤ cost ∨ 3*40+38+1-2 ≤ cost ∨ 3*37+47+1-2 ≤ cost ∨
    4*40-2 ≤ cost ∨ 4*37+38-2 ≤ cost ∨ 5*37-2 ≤ cost) :
    2265 ≤ 738+cost+615+755 ∧ 2301 ≤ 738+cost+615+791 := by omega

-- Slicing before any possible terminal. Excluding one fortunate exit
-- through an individual class is NOT enough: all origins must be covered.
theorem firstSlice (i j n : Nat) (a : i ≤ 99) (h : 104 ≤ j) (z : j ≤ n) :
    i < j ∧ i < n := by omega
theorem pullback {X Y : Type} (real : X → Y → Prop)
    (preimage : X → Prop) (sell : Y → Prop) (can : X → Y → Prop)
    (post : X → Prop)
    (arc : ∀ x y, real x y → can x y)
    (hit : ∀ x, preimage x → ∃ y, real x y ∧ sell y)
    (keep : ∀ x y, can x y → sell y → post x) :
    ∀ x, preimage x → post x := by
  intro x h
  obtain ⟨y,f,b⟩ := hit x h
  exact keep x y (arc x y f) b

#print axioms needed
#print axioms bridge
#print axioms splice
#print axioms wall
#print axioms slide
#print axioms aperture
#print axioms overhead
#print axioms reenter
#print axioms coldExit
#print axioms fall5
#print axioms row5
#print axioms grant
#print axioms noCast
#print axioms corridorFacts
#print axioms totalMotion
#print axioms priorDay
#print axioms freshDrop
#print axioms age
#print axioms door
#print axioms wallClip
#print axioms tenNoCast
#print axioms tenFacts
#print axioms slideTime
#print axioms flatStart
#print axioms price
#print axioms firstSlice
#print axioms pullback
end Sluice
