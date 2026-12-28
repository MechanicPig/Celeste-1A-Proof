import Init
namespace Wash
structure Mark where
  day : Int
  x : Int
  g : Int
  phase : Int
  age : Int
  vx : Int
  vy : Int
  wr : Int
  keep : Int

def Included (s t : Mark) : Prop :=
  s.day = t.day ∧ s.x = t.x ∧ s.g = t.g ∧ s.phase = t.phase ∧ s.age = t.age ∧
  s.vx ≤ t.vx ∧ s.vy ≤ t.vy ∧ s.wr ≤ t.wr ∧ s.keep ≤ t.keep

theorem compose (s t u : Mark) (a : Included s t) (b : Included t u) : Included s u := by
  unfold Included at *
  obtain ⟨l, m, r, q, c, v, y, w, k⟩ := a
  obtain ⟨L, M, R, Q, C, V, Y, W, K⟩ := b
  exact ⟨l.trans L, m.trans M, r.trans R, q.trans Q, c.trans C,
    Int.le_trans v V, Int.le_trans y Y, Int.le_trans w W, Int.le_trans k K⟩

theorem payer (arrivals : Mark → Prop) (physical : Mark → Int → Prop)
    (u : Mark) (later tail : Int) (time : u.day ≤ later)
    (actual : physical u tail) (last : 21 ≤ tail)
    (checked : u.day ≤ 182 → ∃ t : Mark, arrivals t ∧ Included u t)
    (post : ∀ t v : Mark, arrivals t → Included v t → physical v tail → 204 ≤ t.day + tail) :
    204 ≤ later + tail := by
  by_cases cut : u.day ≤ 182
  · obtain ⟨t, a, b⟩ := checked cut
    have q := post t u a b actual
    have d := b.1
    omega
  · omega

theorem residual (entry e tFirst i j liftLen : Int) (old : e ≤ 4)
    (bound : entry ≤ 147) (minDay : 153 ≤ tFirst)
    (live : i + j ≤ e + liftLen) :
    entry + i - tFirst + j ≤ liftLen := by omega

theorem day (d i v : Int) (a : d ≤ 182) (h : d ≥ 153)
    (b : 1 ≤ i) (c : d + i ≤ 203) (clock : v = d - 153 + i) :
    1 ≤ d - 153 + 1 ∧ d - 153 + 1 ≤ 30 ∧ 1 ≤ v ∧ v ≤ 50 := by omega

theorem charges (T t m n : Int) (a : 1 ≤ m) (b : m + 12 ≤ n)
    (c : n ≤ t) (resumable : t ≤ T) (life : T ≤ 14) : 1 ≤ m ∧ m ≤ 2 := by omega

theorem third (a b c t : Int) (begin : 0 < a) (space1 : a+12 ≤ b)
    (space2 : b+12 ≤ c) (last : c ≤ t) (life : t ≤ 17) : False := by omega

theorem buyTwo (old x y : Int) (o : old ≤ 171)
    (mx : x ≤ (old + 206)*1201) (my : y ≤ (x + 206000)*1201) :
    y < 800000000 := by omega

theorem crossing (u : Int) (top : 1000000*u ≤ 1201*(250*1201+206000)) : u < 650 := by omega

theorem latest (g : Int) (pressure : g ≤ 1158000 + 32000 + 10*5000) :
    g < 1243000 := by omega

theorem ptr (g : Int) (p : g ≤ 1153000 + 2001 + 12*5000 + 7*3000) :
    g < 1243000 := by omega

theorem lateRight (x k : Int) (a : 10 ≤ k) (b : x ≤ 2228 + (13-k)*(11+5+2)) :
    x ≤ 2282 := by omega

theorem burnt (height : Int)
    (h : height ≤ 1215000 + 4*4001 + 3*5000 + 4769 + 4302) :
    height < 1255994 := by omega

theorem firstAfterDash (request now : Int) (first : request ≥ 1)
    (resumed : request + 12 ≤ now) : now ≥ 13 := by omega

theorem oldX (speed : Int) (s : speed*1000000 ≤ 1201*1201*(325+206)) :
    speed < 780 := by omega

theorem join (x y : Int) (front : 738+157+654 ≤ x) (tail : 802 ≤ y) :
    2351 ≤ x+y := by omega

#print axioms compose
#print axioms payer
#print axioms residual
#print axioms day
#print axioms charges
#print axioms third
#print axioms buyTwo
#print axioms crossing
#print axioms latest
#print axioms ptr
#print axioms lateRight
#print axioms burnt
#print axioms firstAfterDash
#print axioms oldX
#print axioms join
end Wash
