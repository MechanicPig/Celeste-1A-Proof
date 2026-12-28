import Init
set_option maxHeartbeats 64000000
set_option maxRecDepth 16000
namespace Harbor

/- In the quotient the time-of-deposit may be cheaper than the
feasible time. It is NOT allowed to be dearer. In particular an
overlap of observations is not used as equality of future languages. -/
theorem replaceComplete {S : Type} (suffix : S → Nat → Prop)
    (x y : S) (a b n : Nat) (sim : ∀ i, suffix y i → ∃ j, j ≤ i ∧ suffix x j)
    (earlier : a ≤ b) (legal : suffix y n) :
    ∃ m, suffix x m ∧ a+m ≤ b+n := by
  obtain ⟨j, hj, ok⟩ := sim n legal
  exact ⟨j,ok,by omega⟩

theorem oneSided {S A : Type} (b : Nat) (eligible : S → Prop)
    (cost : S → Nat) (cover : S → A → Prop)
    (price : A → Nat) (needed : A → Nat)
    (represent : ∀ s, eligible s → ∃ a, cover s a)
    (sound : ∀ s a, cover s a → price a + needed a ≤ cost s)
    (cut : ∀ a, b ≤ price a + needed a) :
    ∀ s, eligible s → b ≤ cost s := by
  intro s hs
  obtain ⟨a,ha⟩ := represent s hs
  exact Nat.le_trans (cut a) (sound s a ha)

-- Later births are separate source vertices, not descendants
-- of a prior color. At a merge the mark is the OR of all parents.
theorem color (born fin : Nat) (pass bad : Nat → Prop)
    (newBad : ∀ i, born ≤ i → i < fin → ¬pass i → bad (i+1))
    (propagate : ∀ i, born < i → i < fin → bad i → bad (i+1))
    (clean : ¬bad fin) : ∀ i, born ≤ i → i < fin → pass i := by
  intro i hi h
  apply Classical.byContradiction
  intro leak
  have spread : ∀ j, i < j → j ≤ fin → bad j := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      intro hv hw
      by_cases eq : i=j
      · subst j
        exact newBad i hi h leak
      · exact propagate j (by omega) (by omega) (ih (by omega) (by omega))
  exact clean (spread fin h (Nat.le_refl _))

theorem projected {A : Type} (stamp : A → Nat) (keep : Nat → Nat → Prop)
    (p q : Nat → A) (i : Nat)
    (same : stamp (p i) = stamp (q i)) (ok : keep i (stamp (p i))) :
    keep i (stamp (q i)) := by rw [← same]; exact ok

theorem calendar (origin arrival bill actual dur : Nat)
    (cheap : origin ≤ arrival) (steps : actual = arrival + dur)
    (paid : 69 ≤ actual) (w : actual ≤ bill) :
    max 69 (origin+dur) ≤ actual ∧ dur ≤ bill-origin := by omega
theorem sameCut (r c : Nat) (passed : 23 ≤ r) (window : r+c≤78) :
    22+c ≤ 23+c ∧ 23+c≤78 ∧ c≤55 ∧ c<56 := by omega
theorem windows (x : Nat) (l : 23≤x) (r : x≤68) :
    (23≤x ∧ x≤24) ∨ (25≤x ∧ x≤27) ∨ (28≤x ∧ x≤30) ∨
    (31≤x ∧ x≤34) ∨ (35≤x ∧ x≤39) ∨ (40≤x ∧ x≤46) ∨
    (47≤x ∧ x≤68) := by omega
theorem resetWindows (x : Nat) (l : 17≤x) (r : x≤44) :
    (17≤x ∧ x≤20) ∨ (21≤x ∧ x≤24) ∨ (25≤x ∧ x≤33) ∨
    (34≤x ∧ x≤44) := by omega
theorem ticket (r p n : Nat) (influence : r+10 ≤ p) (seen : p≤n) :
    r≤n-10 := by omega
theorem birthDate (l t i n : Nat) (h : l ≤ t) (pay : l + n = 123)
    (day : i = t+1-l) : i + (122-t) = n ∨ 122<t := by omega
theorem dormant (r h : Nat) (cap : h≤1930000+4001*r)
    (upper : 2019000≤h) : 43≤r+24 := by omega
theorem meet (r t : Nat) (opened : 43≤r) (low : r ≤ t)
    (limit : t≤91) : t-r ≤ 48 ∧ (t≤80 → t-r≤37) := by omega
theorem oldCredit (k : Nat) (h : 12 ≤ k) : 10 < k := by omega
theorem bottom (g h : Int) (low : g≤1891) (size : h≤11) :
    -g-h > -1908+4 := by omega
theorem front (oldLeft newLeft x : Int)
    (a : oldLeft+28 ≤ x) (b : x < newLeft+28) :
    0 < newLeft+28-x ∧ newLeft+28-x ≤ newLeft-oldLeft := by omega
theorem under (f h : Nat) (a : 118≤f) (b : h≤6) :
    112+h ≤ f := by omega
theorem around (r n : Nat) (quiet : r+22≥n) :
    n ≤ r+10+12 ∧ n ≤ r+11+11 := by omega
theorem seenChip (r n : Nat) (h : r+23 ≤ n) (cap : n≤r+28) :
    (r+11)+6≥n-11 ∧ n-20 < r+11 := by omega
theorem lastChip (p n : Nat) (late : p+20>n) :
    n-9≤p+12 := by omega
theorem earlyRider (r n : Nat) (a : r+23≤n) (b : n≤r+28) :
    n-r=23 ∨ n-r=24 ∨ n-r=25 ∨ n-r=26 ∨ n-r=27 ∨ n-r=28 := by omega
theorem aboveCar (g : Nat) (portal : 2135≤max 2041 (g+1)) :
    2120+11 < g ∧ 2120+6<g := by omega
theorem highChip (g : Nat) (finish : 2147≤max 2041 (g+1)) :
    2136+6<g := by omega
theorem noBlind (g : Nat) (a : 2135≤max 2041 (min 2126 (g+1))) :
    False := by omega
theorem strand (k : Nat) (zero : k=0)
    (credit : Prop) (needs : credit → k>0) : ¬credit := by
  intro h
  have := needs h
  omega

def slab (t : Nat) : Nat :=
  if t≤73 then 740 else if t≤74 then 780 else if t≤75 then 820 else
  if t≤76 then 880 else if t≤77 then 930 else 1020
theorem aligned (r t : Nat) (h : r≤t) :
    slab r ≤ slab t := by
  unfold slab
  repeat first | split | omega
theorem rounded (v budget next : Int) (credit : v≤6*budget)
    (half : 6*next≤v+3) : next≤budget := by omega
theorem covers (t n v : Nat) (_from9 : 69 ≤ t)
    (cheap : t ≤ 78 → (73 ≤ t ∧ v ≤ slab t) ∨ 123 ≤ t+n)
    (g1 : v≤740 → 50≤n) (g7 : v≤780 → 49≤n) (g2 : v≤820 → 48≤n)
    (g6 : v≤880 → 47≤n) (g5 : v≤930 → 46≤n) (g3 : v≤1020 → 45≤n)
    (bridge : t≤80 → 44≤n) (extend : t≤91 → 42≤n)
    (older : 36≤n) : 123≤t+n := by
  by_cases end0 : t≤78
  · rcases cheap end0 with left | ok
    · rcases left with ⟨l,r⟩
      unfold slab at r
      repeat first | split at r | omega
    · exact ok
  · omega

theorem stampEarly (t n h : Nat) (a : 69≤t)
    (low : 33≤n ∨ (14≤h ∧ 14≤n)) : 123 ≤ t+h+26+n := by omega
theorem stampLate (t n : Nat) (a : 91<t)
    (floor : 8≤n) : 123≤t+26+n := by omega
theorem anyReset (t n : Nat) (_a : 51≤t) (_h : 69≤t+24)
    (later : 123≤t+24+n) : 123+2≤t+26+n := by omega

theorem routePrices :
    123+80+199=402 ∧ 4*37+(12-2)+(21-2)+min 26 (30-2)+199=402 ∧
    40+(69-2)+111+(16-2)+174=406 ∧ 40+(69-2)+111+(12-2)+174=402 ∧
    40+(69-2)+148+174=429 ∧ 6*37+(12-2)+174=406 := by decide
theorem routeMin (i : Nat) (b : i<6) (A : Nat → Nat)
    (direct : 402≤A 0) (cold : 402≤A 1) (last : 406≤A 2)
    (extra : 402≤A 3) (d : 429≤A 4) (six : 406≤A 5) : 402≤A i := by
  have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases this with h|h|h|h|h|h <;> subst i <;> omega
theorem ordinary (a b c : Nat) (p : 1651≤a) (q : 402≤b)
    (r : 169+288+47≤c) : 2557≤a+b+c := by omega
theorem remaining (t : Nat) (arms :
    906≤t ∨ 939≤t ∨ 1044≤t ∨ 1079≤t ∨ 1050≤t ∨
    1229≤t ∨ 1032≤t ∨ 962≤t) : 2557≤1651+t := by omega
theorem nativeTime :
    2557*17=43469 ∧ 2887*17=49079 ∧ 2887-2557=330 := by decide

#print axioms replaceComplete
#print axioms oneSided
#print axioms color
#print axioms projected
#print axioms calendar
#print axioms sameCut
#print axioms windows
#print axioms resetWindows
#print axioms ticket
#print axioms birthDate
#print axioms dormant
#print axioms meet
#print axioms oldCredit
#print axioms bottom
#print axioms front
#print axioms under
#print axioms around
#print axioms seenChip
#print axioms lastChip
#print axioms earlyRider
#print axioms aboveCar
#print axioms highChip
#print axioms noBlind
#print axioms strand
#print axioms aligned
#print axioms rounded
#print axioms covers
#print axioms stampEarly
#print axioms stampLate
#print axioms anyReset
#print axioms routePrices
#print axioms routeMin
#print axioms ordinary
#print axioms remaining
#print axioms nativeTime
end Harbor
