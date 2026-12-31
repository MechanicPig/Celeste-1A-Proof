import Dory

namespace Keel

-- Components are signed integer upper bounds. For actual values before
-- the camera we can use floor(scale * speed) because both bounds and
-- the rounded result are integers at this scale.
structure Interval where
  hi : Int
  neg : Int

def Holds (i : Interval) (v : Int) := -i.neg ≤ v ∧ v ≤ i.hi

def Camera (e before after : Int) := before-e ≤ after ∧ after ≤ before+e

def Agrees (a b : Interval) (e : Int) :=
  -e ≤ b.neg+a.hi ∧ -e ≤ b.hi+a.neg

def Take (a b : Interval) (e : Int) :=
  Interval.mk (min b.hi (a.hi+e)) (min b.neg (a.neg+e))

def Wider (a b : Interval) := a.hi ≤ b.hi ∧ a.neg ≤ b.neg

theorem compatible {a b : Interval} {e v u : Int}
    (pre : Holds a v) (post : Holds b u) (cam : Camera e v u) :
    Agrees a b e := by
  unfold Holds at pre post
  unfold Camera at cam
  unfold Agrees
  omega

theorem purchase {a all b : Interval} {e v u : Int}
    (pre : Holds a v) (le : Wider a all)
    (post : Holds b u) (cam : Camera e v u) :
    Holds (Take all b e) u := by
  unfold Holds at pre post
  unfold Camera at cam
  unfold Wider at le
  change -min b.neg (all.neg+e) ≤ u ∧ u ≤ min b.hi (all.hi+e)
  omega

theorem overlap {a : Interval} {u : Int} (pre : Holds a u) : 0 ≤ a.hi+a.neg := by
  unfold Holds at pre
  omega

-- All states in a merged slot retain a complete-row covering witness;
-- this does NOT construct an attaining speed from the maxima.
def hull (a b : Interval) := Interval.mk (max a.hi b.hi) (max a.neg b.neg)

theorem cover {a : Interval} {xs : List Interval} (occurs : a ∈ xs)
    (initial : Interval) : Wider a (xs.foldr hull initial) := by
  induction xs with
  | nil => simp at occurs
  | cons b bs ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp occurs with rfl|past
    · simp only [Wider,hull]
      omega
    have j := ih past
    unfold Wider at j
    simp only [Wider,hull]
    omega

def Section (r d : Nat) : Prop :=
  (25 ≤ r ∧ r ≤ 26 ∧ d ≤ 55) ∨
  (28 ≤ r ∧ r ≤ 29 ∧ d ≤ 52) ∨
  (31 ≤ r ∧ r ≤ 32 ∧ d ≤ 44) ∨
  (31 ≤ r ∧ r ≤ 32 ∧ 45 ≤ d ∧ d ≤ 49) ∨
  (33 ≤ r ∧ r ≤ 34 ∧ d ≤ 44) ∨
  (35 ≤ r ∧ r ≤ 36 ∧ d ≤ 45)

-- The real trigger r is not necessarily equal to the earliest date b.
theorem dates {b d r F : Nat} (price : F=59 ∨ F=60) (first : b ≤ r)
    (legal : 71+F+((r+d)-(b+d)) ≤ 131) :
    r=b ∨ (F=59 ∧ r=b+1) := by
  have := Dory.slack first legal
  omega

theorem rail {r d : Nat} (h : Section r d) : r < 24+17 ∧ d ≤ 55 := by
  unfold Section at h
  omega

-- The two coordinates are from a single reported hit on the same
-- packet. The two maxima over all hits need not be attained together.
structure Receipt where
  preX : Interval
  preY : Interval
  postX : Interval
  postY : Interval
  v : Int
  w : Int
  x : Int
  y : Int

def Realized (s : Receipt) : Prop :=
  Holds s.preX s.v ∧ Holds s.preY s.w ∧
  Camera 3 s.v s.x ∧ Camera 30 s.w s.y ∧
  Holds s.postX s.x ∧ Holds s.postY s.y

def Seen (s : Receipt) :=
  Agrees s.preX s.postX 3 ∧ Agrees s.preY s.postY 30

theorem both {s : Receipt} (truePath : Realized s) : Seen s := by
  obtain ⟨a,b,h,j,c,d⟩ := truePath
  exact ⟨compatible a c h,compatible b d j⟩

def Settle (s : Receipt) (r d : Nat) : Prop :=
  Section r d ∧
  (Seen s → False ∨
    ∃ ax ay, Wider s.preX ax ∧ Wider s.preY ay ∧
      (Holds (Take ax s.postX 3) s.x → Holds (Take ay s.postY 30) s.y → False))

theorem reject {s r d} (real : Realized s) (back : Settle s r d) : False := by
  obtain ⟨_,response⟩ := back
  have hit := response (both real)
  obtain ⟨a,b,h,j,c,e⟩ := real
  rcases hit with fail|⟨ax,ay,x,y,stop⟩
  · exact fail
  exact stop (purchase a x c h) (purchase b y e j)

def Promised (t n : Nat) :=
  ∃ b d r F xs, 71 ≤ b+d ∧ b ≤ r ∧ t=r+d ∧
    Span.Pages (b+d+n-71) 60 xs ∧ F ∈ xs ∧
    (F ≤ 60 → (F=59 ∨ F=60) ∧
      ((r=b ∨ (F=59 ∧ r=b+1)) → ∃ s, Realized s ∧ Settle s r d))

theorem paid {t n : Nat} (h : Promised t n) : 132 ≤ t+n := by
  obtain ⟨b,d,r,F,xs,age,first,rfl,p,q,tag⟩ := h
  by_cases cheap : r+d+n ≤ 131
  · have f := Shoal.invoice (t:=r+d) p (by omega) age (by omega) q
    obtain ⟨range,app⟩ := tag (by omega)
    obtain ⟨s,w,book⟩ := app (dates (d:=d) range first (by omega))
    exact False.elim (reject w book)
  omega

-- The remaining branches come with their unchanged, larger prices.
def Gate (g : Nat) :=
  (∃ t n, Promised t n ∧ t+n+80 ≤ g) ∨
  (∃ t k n, 87 ≤ t ∧ t ≤ 91 ∧ 43 ≤ k ∧ k+12 ≤ t ∧
    (12 ≤ t-k → t-k ≤ 48 → n ≤ 46 → False) ∧ t+n+80 ≤ g) ∨
  (∃ t n, ((92 ≤ t ∧ 42 ≤ n) ∨ (100 ≤ t ∧ 36 ≤ n)) ∧ t+n+80 ≤ g) ∨
  (∃ v, (v ∈ Shoal.detours ∨ ∃ y ∈ Shoal.resets, v=80+y) ∧ v ≤ g)

theorem gate {g : Nat} (h : Gate g) : 212 ≤ g := by
  rcases h with ⟨t,n,q,r⟩ | ⟨t,k,n,a,b,c,d,e,f⟩ | ⟨t,n,wide,w⟩ | ⟨v,h,z⟩
  · have := paid q; omega
  · have := Shoal.late a b c d e; omega
  · omega
  · have := Shoal.side h; omega

theorem ordinary {g z : Nat} (a : Gate g) (b : Span.Crossing 172 z) :
    Shoal.East 3 ≤ g+z := by
  have := gate a
  have := Span.cross b
  unfold Shoal.East
  omega

theorem secondary {t : Nat} {f : Chapter.First}
    (h : Shoal.Bill (fun e => 235 ≤ e) 3 f t) : 2692 ≤ t := by
  have r := Shoal.total (d:=235) (by decide) (fun x => x) h
  cases f <;> simp [Shoal.rate] at r <;> omega

theorem viaWest {t : Nat} (h : Shoal.Bill Sill.Passage 3 .west t) : 2741 ≤ t :=
  Shoal.total (by decide) Sill.handoff h

theorem chapter (feasible : Nat → Prop)
    (covers : ∀ t, feasible t → t ≤ 2886 → ∃ f, Shoal.Bill Sill.Passage 3 f t)
    {t : Nat} (w : feasible t) : 2693 ≤ t :=
  Shoal.chapter feasible (by decide) covers w

theorem times : 2693*17=45781 ∧ 2887-2693=194 ∧ 194*17=3298 := by decide

#print axioms compatible
#print axioms purchase
#print axioms overlap
#print axioms cover
#print axioms dates
#print axioms rail
#print axioms both
#print axioms reject
#print axioms paid
#print axioms gate
#print axioms ordinary
#print axioms secondary
#print axioms viaWest
#print axioms chapter
#print axioms times
end Keel
