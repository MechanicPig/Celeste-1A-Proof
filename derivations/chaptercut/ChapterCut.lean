/- Generated from the original 1A map. No route list or velocity cap. -/
import End52
namespace ChapterCut
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
structure Box where
  x : Int
  y : Int
  w : Int
  h : Int
def rect : Array Box := #[⟨0,0,320,180⟩,
⟨3352,-2416,320,224⟩,
⟨3672,-2416,320,224⟩,
⟨3032,-2376,320,180⟩,
⟨2712,-2376,320,180⟩,
⟨3352,-2680,408,264⟩,
⟨3032,-2640,320,180⟩,
⟨3408,-2912,416,232⟩,
⟨3824,-3024,320,344⟩,
⟨3088,-3008,320,200⟩,
⟨240,-184,320,180⟩,
⟨496,-368,320,180⟩,
⟨872,-736,320,180⟩,
⟨736,-552,320,180⟩,
⟨1024,-1024,320,288⟩,
⟨1344,-824,320,200⟩,
⟨704,-1024,320,288⟩,
⟨1296,-1208,320,180⟩,
⟨1616,-1216,392,192⟩,
⟨2008,-1384,320,288⟩,
⟨2328,-1456,320,180⟩,
⟨976,-1208,320,180⟩,
⟨656,-1208,320,180⟩,
⟨2536,-1672,320,216⟩,
⟨2856,-1672,368,216⟩,
⟨2008,-1584,320,200⟩,
⟨656,-1392,384,180⟩,
⟨2696,-1856,320,180⟩,
⟨3016,-1904,320,180⟩,
⟨2056,-1888,320,304⟩,
⟨2376,-1888,320,216⟩,
⟨3240,-2088,320,180⟩,
⟨3560,-2192,320,180⟩,
⟨3880,-2192,320,180⟩,
⟨2696,-2048,320,192⟩,
⟨3840,-3208,320,180⟩,
⟨1688,-1528,320,232⟩,
⟨952,-1664,736,180⟩
]
def fee : Array Nat := #[0,7,7,6,6,7,6,7,7,6,1,2,4,3,4,4,3,4,4,4,4,4,3,5,5,4,3,6,6,5,5,7,7,7,6,8,4,4]
abbrev Room := Fin 38
def getR (i : Room) : Box := rect[i.val]'(by decide +revert)
def pot (i : Room) : Nat := fee[i.val]'(by decide +revert)
def edge (a b : Room) : Bool := Id.run do
  let p := getR a
  let q := getR b
  return (p.x < q.x+q.w && q.x < p.x+p.w) ||
         (p.y < q.y+q.h && q.y < p.y+p.h)
theorem step : ∀ a b : Room, edge a b = true → pot b ≤ pot a+1 := by decide
def start : Room := ⟨0,by decide⟩
def finish : Room := ⟨35,by decide⟩
theorem endpoints : pot start=0 ∧ pot finish=8 := by decide
-- hi is the maximum potential ever visited in the current valid attempt.
-- A free reload to ANY already visited room cannot grow that maximum.
inductive FirstVisits : Nat → Nat → Prop where
  | init : FirstVisits 0 0
  | back {n hi} : FirstVisits n hi → FirstVisits n hi
  | first {n hi} (a b : Room) : FirstVisits n hi → pot a ≤ hi →
      edge a b = true → FirstVisits (n+1) (max hi (pot b))
theorem budget {n hi} (z : FirstVisits n hi) : hi ≤ n := by
  induction z with
  | init => decide
  | back _ ih => exact ih
  | first a b _ par h ih =>
    have hb := step a b h
    omega
theorem globalCut {n hi paid} (z : FirstVisits n hi) (reached : pot finish ≤ hi)
    (interior : 37*n ≤ paid) : 296 ≤ paid := by
  have a := budget z
  have b := endpoints.2
  omega
-- Inverse one-update query. Centres can be half-integers, so use twice
-- their coordinates. Antecedent on previous height is EXPLICIT: no
-- claim here about arbitrary unbounded scripted displacement.
theorem requiredFinalRise {top prev2 now2 : Int} (bounded : 2*(top-24) ≤ prev2)
    (lookup : now2-24 < 2*(-3028)) : 2*(top+3028-36) < prev2-now2 := by omega
end ChapterCut
#print axioms ChapterCut.step
#print axioms ChapterCut.globalCut
