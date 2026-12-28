import Init
set_option maxHeartbeats 50000000
set_option maxRecDepth 1024
namespace Hem
abbrev Rows := List (List Nat)
def cell (m : Rows) (t k : Nat) : Nat := (m.getD t []).getD k 0
def gift (h low v : Nat) := if low ≤ h then v else 0
def lift (h : Nat) := max h (gift h 2118000 2121000)
def foot (e : Bool) (s : Nat) :=
  if !e && s == 2128000 then 2118000 else s-16000
def permit (e : Bool) :=
  if e then [2040000,2088000,2128000,2160000] else [2040000,2088000,2104000,2128000,2160000]
def perks (e : Bool) (h : Nat) (snap : Bool) : List Nat → Nat
  | [] => h
  | s::ss =>
    let d := gift h (foot e s) (min (s+1000) (h+1000))
    let p := if snap then gift h (s-6000) (min (s+1000) (h+7000)) else 0
    max (max d p) (perks e h snap ss)
def shelf (h : Nat) : List Nat → Nat
  | [] => h+3000
  | s::ss => max (gift h (s-4000) (min (s+1000) (h+4001))) (shelf h ss)
def face (w : Bool) (i h : Nat) :=
  let y := lift h
  perks w y (i == 3 || i == 4) (permit w)
def flight (w : Bool) (i h : Nat) :=
  let b := face w i h
  lift (if i = 4 then shelf b [2040000,2048000,2072000,2088000,2104000,2112000,2120000,
    2128000,2136000,2144000,2176000]
    else b + (if i = 0 then 3000 else if i = 1 then 0 else 4001))
def edges (k : Nat) : List (Nat × Nat) :=
  if k = 0 then [(1,3),(12,3)] else
  if k ≤ 10 then [(k+1,2)] else
  if k = 11 then [(11,0),(0,1)] else
  [(if k = 21 then 11 else k+1,4)]
theorem rise {a b x y : Nat} (p : Nat) (d : a ≤ b) (v : x ≤ y) :
    gift a p x ≤ gift b p y := by
  unfold gift; split <;> split <;> omega
theorem both {a b c d : Nat} (l : a ≤ b) (r : c ≤ d) :
    max a c ≤ max b d := by omega
theorem inc {a b : Nat} (s q : Nat) (h : a ≤ b) :
    min (s+1000) (a+q) ≤ min (s+1000) (b+q) := by omega
theorem liftMono {x y : Nat} (u : x ≤ y) : lift x ≤ lift y :=
  both u (rise _ u (Nat.le_refl _))
theorem bonuses (e : Bool) {x y : Nat} (h : x ≤ y) (s : Bool) (l : List Nat) :
    perks e x s l ≤ perks e y s l := by
  induction l with
  | nil => exact h
  | cons p l ih =>
    have f := rise (foot e p) h (inc p 1000 h)
    have v := rise (p-6000) h (inc p 7000 h)
    rw [perks,perks]
    apply both _ ih
    apply both f
    split
    · exact v
    · exact Nat.le_refl _
theorem shelfMono {x y : Nat} (h : x ≤ y) (l : List Nat) : shelf x l ≤ shelf y l := by
  induction l with
  | nil => exact Nat.add_le_add_right h 3000
  | cons p l ih => exact both (rise (p-4000) h (inc p 4001 h)) ih
theorem portMono (w : Bool) (i : Nat) {x y : Nat} (h : x ≤ y) :
    face w i x ≤ face w i y := by
  have g := liftMono h
  exact bonuses w g (i == 3 || i == 4) (permit w)
theorem fly (w : Bool) (i : Nat) {x y : Nat} (h : x ≤ y) :
    flight w i x ≤ flight w i y := by
  have k := portMono w i h
  unfold flight; dsimp only
  apply liftMono
  split
  · exact shelfMono k _
  · exact Nat.add_le_add_right k _

-- Finish at the roof, with any number of possibly non-maximal steps.
inductive Can (w : Bool) : Nat → Nat → Nat → Prop where
  | done {k h : Nat} : 2187000 ≤ h → Can w 0 k h
  | more {k h i j u n : Nat} : (j,i) ∈ edges k → u ≤ flight w i h →
        Can w n j u → Can w (n+1) k h

def check (w : Bool) (r : Rows) (budget : Nat) :=
  (List.range (budget+1)).all fun b => (List.range 22).all fun k =>
    decide (cell r b k ≤ 2187000) &&
    (if b = 0 then true else (edges k).all fun e =>
      decide (e.1 < 22 ∧ flight w e.2 (cell r b k - 1) < cell r (b-1) e.1))

theorem demand {w : Bool} {r : Rows} {maxB n k h : Nat}
    (verified : check w r maxB = true) (p : Can w n k h)
    (valid : k < 22) {b : Nat} (d : n ≤ b) (s : b ≤ maxB) : cell r b k ≤ h := by
  have test (t j : Nat) (a : t ≤ maxB) (e : j < 22) :=
    (Bool.and_eq_true _ _).mp (List.all_eq_true.mp
      (List.all_eq_true.mp verified t (List.mem_range.mpr (by omega))) j (List.mem_range.mpr e))
  induction p generalizing b with
  | done f =>
    exact Nat.le_trans (of_decide_eq_true (test b _ s valid).1) f
  | @more k h i j u n mem small _ ih =>
    have pass := (test b k s valid).2
    rw [if_neg (by omega)] at pass
    have step := of_decide_eq_true (List.all_eq_true.mp pass (j,i) mem)
    have q := ih step.1 (b:=b-1) (by omega) (by omega)
    apply Nat.le_of_not_lt
    intro bad
    have a : h ≤ cell r b k - 1 := by omega
    exact Nat.not_le_of_lt step.2 (Nat.le_trans q (Nat.le_trans small (fly w i a)))

-- 9 entry cap for day 47: code 11 saturates non-dashing actors,
-- codes 2 and 13 are the two differently priced active progress keys.
def paid (r : Rows) (n : Nat) (x : List Nat) :=
  (List.range 22).all fun k => decide (x.getD k 0 < cell r n k)
theorem exclude {w : Bool} {r : Rows} {k h t : Nat} {x : List Nat}
    (ok : check w r 33 = true) (p : Can w t k h) (j : k < 22)
    (u : h ≤ x.getD k 0) {n : Nat} (d : n ≤ 33) (v : paid r n x = true) :
    n < t := by
  have m := of_decide_eq_true (List.all_eq_true.mp v k (List.mem_range.mpr j))
  by_cases b : t ≤ n
  · exact False.elim (Nat.not_le_of_lt m (Nat.le_trans (demand ok p j b d) u))
  · omega

set_option maxRecDepth 8192
def d47 : List Nat := [0, 0, 2055000, 0, 0, 0, 0, 0, 0, 0, 0, 2054000, 0, 2055000, 0, 0, 0, 0, 0, 0, 0, 0]
def d48 : List Nat := [2059000, 2059000, 2059000, 2059000, 2059000, 2059000, 2059000, 2059000, 2059000, 2059000, 2059000, 2059000, 2059000, 2059000, 2059000, 2059000, 2059000, 2059000, 2059000, 2059000, 2059000, 2059000]
def d49 : List Nat := [2063000, 2063000, 2063000, 2063000, 2063000, 2063000, 2063000, 2063000, 2063000, 2063000, 2063000, 2063000, 2063000, 2063000, 2063000, 2063000, 2063000, 2063000, 2063000, 2063000, 2063000, 2063000]
def left : Rows := [
  [2187000,2187000,2187000,2187000,2187000,2187000,2187000,2187000,2187000,2187000,2187000,2187000,2187000,2187000,2187000,2187000,2187000,2187000,2187000,2187000,2187000,2187000],
  [2182999,2182999,2182999,2182999,2182999,2182999,2182999,2182999,2182999,2182999,2182999,2184000,2184000,2184000,2184000,2184000,2184000,2184000,2184000,2184000,2184000,2184000],
  [2178998,2178998,2178998,2178998,2178998,2178998,2178998,2178998,2178998,2178998,2179999,2181000,2181000,2181000,2181000,2181000,2181000,2181000,2181000,2181000,2181000,2181000],
  [2174997,2174997,2174997,2174997,2174997,2174997,2174997,2174997,2174997,2175998,2176999,2178000,2178000,2178000,2178000,2178000,2178000,2178000,2178000,2178000,2178000,2178000],
  [2170996,2170996,2170996,2170996,2170996,2170996,2170996,2170996,2171997,2172998,2173999,2174997,2175000,2175000,2175000,2175000,2175000,2175000,2175000,2175000,2175000,2175000],
  [2166995,2166995,2166995,2166995,2166995,2166995,2166995,2167996,2168997,2169998,2170996,2170996,2172000,2172000,2172000,2172000,2172000,2172000,2172000,2172000,2172000,2171997],
  [2162994,2162994,2162994,2162994,2162994,2162994,2163995,2164996,2165997,2166995,2166995,2166995,2169000,2169000,2169000,2169000,2169000,2169000,2169000,2169000,2168997,2167996],
  [2154000,2157993,2157993,2157993,2157993,2158994,2159995,2161996,2162994,2162994,2162994,2162994,2166000,2166000,2166000,2166000,2166000,2166000,2166000,2165997,2164996,2163995],
  [2152992,2152992,2152992,2152992,2153993,2154994,2156995,2157993,2157993,2157993,2157993,2153000,2163000,2163000,2163000,2163000,2163000,2163000,2162997,2161996,2154000,2154000],
  [2147991,2147991,2147991,2148992,2149993,2151994,2152992,2152992,2152992,2152992,2147999,2149000,2154000,2154000,2154000,2154000,2154000,2154000,2154000,2150000,2150000,2149000],
  [2143990,2143990,2144000,2144992,2146993,2147991,2147991,2147991,2147991,2143998,2144000,2145000,2150000,2150000,2150000,2150000,2150000,2150000,2146000,2146000,2145000,2145000],
  [2139989,2139999,2140991,2142992,2143990,2143990,2143990,2143990,2139997,2139999,2140999,2142000,2146000,2146000,2146000,2146000,2146000,2143000,2143000,2140999,2140999,2140999],
  [2135998,2136990,2138991,2139989,2139989,2139989,2139989,2135996,2135998,2136998,2137999,2139000,2143000,2143000,2143000,2143000,2140000,2140000,2137999,2137999,2137999,2139000],
  [2132989,2134990,2135988,2135988,2135988,2135988,2131995,2131997,2132997,2133998,2134999,2135998,2140000,2140000,2140000,2137000,2137000,2134999,2134999,2134999,2136000,2136000],
  [2130989,2131987,2131987,2131987,2131987,2126994,2126996,2127996,2129997,2130998,2131997,2132989,2137000,2137000,2132999,2132999,2131999,2131999,2131999,2132000,2132000,2132000],
  [2122000,2126986,2126986,2126986,2121993,2121995,2122995,2124996,2125997,2126996,2127988,2129989,2132999,2129999,2129999,2122000,2122000,2122000,2122000,2122000,2122000,2129989],
  [2121985,2121985,2121985,2117992,2117994,2118000,2118000,2118000,2121995,2122987,2124988,2118000,2122000,2122000,2118000,2118000,2118000,2118000,2118000,2118000,2122000,2122000],
  [2117984,2117984,2113991,2113993,2113999,2113999,2113999,2117994,2118000,2118000,2113999,2115000,2118000,2115000,2115000,2115000,2115000,2115000,2115000,2118000,2118000,2115000],
  [2113983,2109990,2109992,2109998,2109998,2109998,2113993,2113999,2113999,2109998,2110999,2112000,2112000,2112000,2112000,2112000,2112000,2112000,2115000,2115000,2112000,2112000],
  [2105989,2105991,2105997,2105997,2105997,2109992,2109998,2109998,2105997,2106998,2107999,2109000,2108000,2108000,2108000,2108000,2108000,2112000,2112000,2108000,2108000,2108000],
  [2098000,2100996,2100996,2100996,2105991,2105997,2105997,2100996,2101997,2102998,2103999,2105989,2098000,2098000,2098000,2098000,2108000,2108000,2098000,2098000,2098000,2106000],
  [2092999,2095995,2095995,2100990,2100996,2100996,2095995,2096996,2097997,2098998,2100988,2097000,2094000,2094000,2094000,2098000,2098000,2094000,2094000,2094000,2098000,2098000],
  [2088999,2090994,2095989,2095995,2095995,2090994,2091995,2092996,2093997,2095987,2091999,2091999,2090000,2090000,2094000,2094000,2090000,2090000,2090000,2094000,2094000,2093000],
  [2082000,2090988,2090994,2090994,2085993,2086994,2087995,2088996,2090986,2086998,2086998,2087999,2082000,2090000,2090000,2082000,2082000,2082000,2090000,2090000,2089000,2082000],
  [2076999,2085993,2085993,2080992,2081993,2082994,2083995,2085985,2081997,2081997,2082998,2081000,2082000,2082000,2078000,2078000,2078000,2082000,2082000,2082000,2078000,2082000],
  [2076999,2080992,2075991,2076992,2077993,2078994,2080984,2076996,2076996,2077997,2075999,2075999,2078000,2074000,2074000,2074000,2078000,2078000,2078000,2074000,2078000,2077000],
  [2072999,2071990,2072000,2072992,2073993,2075983,2072000,2072000,2072996,2071998,2071998,2072000,2071000,2071000,2071000,2074000,2074000,2074000,2071000,2074000,2073000,2072000],
  [2066999,2067999,2068991,2069992,2071982,2067999,2067999,2068995,2067997,2067997,2067999,2069000,2068000,2068000,2071000,2071000,2071000,2068000,2071000,2068999,2068000,2068000],
  [2063998,2064990,2065991,2067981,2063998,2063998,2064994,2063996,2063996,2063998,2064999,2066000,2065000,2068000,2068000,2068000,2065000,2068000,2065999,2065000,2065000,2066000],
  [2060989,2061990,2063980,2059997,2059997,2060993,2059995,2059995,2059997,2060998,2061999,2063000,2065000,2065000,2065000,2062000,2065000,2062999,2062000,2062000,2063000,2063000],
  [2057989,2059979,2055996,2055996,2056992,2055994,2055994,2055996,2056997,2057998,2058999,2060000,2062000,2062000,2059000,2062000,2059999,2059000,2059000,2060000,2060000,2060000],
  [2055978,2051995,2051995,2052991,2051993,2051993,2051995,2052996,2053997,2054998,2055999,2057000,2059000,2056000,2059000,2056999,2056000,2056000,2057000,2057000,2057000,2057000],
  [2047994,2047994,2048990,2047992,2047992,2047994,2048995,2049996,2050997,2051998,2052999,2054000,2053000,2056000,2053999,2053000,2053000,2054000,2054000,2054000,2054000,2054000],
  [2043993,2044989,2043991,2043991,2043993,2044994,2045995,2046996,2047997,2048998,2049999,2047994,2053000,2050999,2050000,2050000,2051000,2051000,2051000,2051000,2051000,2051000]]
theorem leftEdges : check false left 33 = true := by decide
theorem leftRow47 : paid left 30 d47 = true := by decide
theorem leftRow48 : paid left 29 d48 = true := by decide
theorem leftRow49 : paid left 28 d49 = true := by decide
theorem leftLeg {k h t d : Nat} (p : Can false t k h) (j : k < 22) (first : 47 ≤ d)
    (a : d = 47 → h ≤ d47.getD k 0) (b : d = 48 → h ≤ d48.getD k 0)
    (c : 49 ≤ d → h ≤ d49.getD k 0) : 78 ≤ d+t := by
  by_cases x : d = 47
  · have z := exclude leftEdges p j (a x) (n:=30) (by decide) leftRow47
    omega
  by_cases y : d = 48
  · have z := exclude leftEdges p j (b y) (n:=29) (by decide) leftRow48
    omega
  have z := exclude leftEdges p j (c (by omega)) (n:=28) (by decide) leftRow49
  omega
def right : Rows := [
  [2187000,2187000,2187000,2187000,2187000,2187000,2187000,2187000,2187000,2187000,2187000,2187000,2187000,2187000,2187000,2187000,2187000,2187000,2187000,2187000,2187000,2187000],
  [2182999,2182999,2182999,2182999,2182999,2182999,2182999,2182999,2182999,2182999,2182999,2184000,2184000,2184000,2184000,2184000,2184000,2184000,2184000,2184000,2184000,2184000],
  [2178998,2178998,2178998,2178998,2178998,2178998,2178998,2178998,2178998,2178998,2179999,2181000,2181000,2181000,2181000,2181000,2181000,2181000,2181000,2181000,2181000,2181000],
  [2174997,2174997,2174997,2174997,2174997,2174997,2174997,2174997,2174997,2175998,2176999,2178000,2178000,2178000,2178000,2178000,2178000,2178000,2178000,2178000,2178000,2178000],
  [2170996,2170996,2170996,2170996,2170996,2170996,2170996,2170996,2171997,2172998,2173999,2174997,2175000,2175000,2175000,2175000,2175000,2175000,2175000,2175000,2175000,2175000],
  [2166995,2166995,2166995,2166995,2166995,2166995,2166995,2167996,2168997,2169998,2170996,2170996,2172000,2172000,2172000,2172000,2172000,2172000,2172000,2172000,2172000,2171997],
  [2162994,2162994,2162994,2162994,2162994,2162994,2163995,2164996,2165997,2166995,2166995,2166995,2169000,2169000,2169000,2169000,2169000,2169000,2169000,2169000,2168997,2167996],
  [2154000,2157993,2157993,2157993,2157993,2158994,2159995,2161996,2162994,2162994,2162994,2162994,2166000,2166000,2166000,2166000,2166000,2166000,2166000,2165997,2164996,2163995],
  [2152992,2152992,2152992,2152992,2153993,2154994,2156995,2157993,2157993,2157993,2157993,2153000,2163000,2163000,2163000,2163000,2163000,2163000,2162997,2161996,2154000,2154000],
  [2147991,2147991,2147991,2148992,2149993,2151994,2152992,2152992,2152992,2152992,2147999,2149000,2154000,2154000,2154000,2154000,2154000,2154000,2154000,2150000,2150000,2149000],
  [2143990,2143990,2144000,2144992,2146993,2147991,2147991,2147991,2147991,2143998,2144000,2145000,2150000,2150000,2150000,2150000,2150000,2150000,2146000,2146000,2145000,2145000],
  [2139989,2139999,2140991,2142992,2143990,2143990,2143990,2143990,2139997,2139999,2140999,2142000,2146000,2146000,2146000,2146000,2146000,2143000,2143000,2140999,2140999,2140999],
  [2135998,2136990,2138991,2139989,2139989,2139989,2139989,2135996,2135998,2136998,2137999,2139000,2143000,2143000,2143000,2143000,2140000,2140000,2137999,2137999,2137999,2139000],
  [2132989,2134990,2135988,2135988,2135988,2135988,2131995,2131997,2132997,2133998,2134999,2135998,2140000,2140000,2140000,2137000,2137000,2134999,2134999,2134999,2136000,2136000],
  [2130989,2131987,2131987,2131987,2131987,2126994,2126996,2127996,2129997,2130998,2131997,2132989,2137000,2137000,2132999,2132999,2131999,2131999,2131999,2132000,2132000,2132000],
  [2122000,2126986,2126986,2126986,2121993,2121995,2122995,2124996,2125997,2126996,2127988,2129989,2132999,2129999,2129999,2122000,2122000,2122000,2122000,2122000,2122000,2129989],
  [2121985,2121985,2121985,2116992,2116994,2117994,2118000,2118000,2121995,2122987,2124988,2118000,2122000,2122000,2118000,2118000,2118000,2118000,2118000,2118000,2122000,2122000],
  [2116984,2116984,2112000,2112000,2112993,2112999,2112999,2116994,2117986,2118000,2112999,2114000,2118000,2114000,2114000,2114000,2114000,2114000,2114000,2118000,2118000,2114000],
  [2112000,2107999,2107999,2108992,2108998,2108998,2112000,2112985,2112999,2108998,2109999,2111000,2111000,2111000,2111000,2111000,2111000,2111000,2114000,2114000,2111000,2111000],
  [2103998,2103998,2104991,2104997,2104997,2107999,2108984,2108998,2104997,2105998,2106999,2108000,2108000,2108000,2108000,2108000,2108000,2111000,2111000,2108000,2108000,2108000],
  [2099997,2100990,2100996,2100996,2103998,2104983,2104997,2100996,2101997,2102998,2103999,2103998,2105000,2105000,2105000,2105000,2108000,2108000,2105000,2105000,2105000,2105000],
  [2096989,2096995,2096995,2099997,2100982,2100996,2096995,2097996,2098997,2099998,2099997,2099997,2100999,2100999,2100999,2105000,2105000,2100999,2100999,2100999,2100999,2100000],
  [2092994,2092994,2095996,2096981,2096995,2092994,2093995,2094996,2095997,2095996,2095996,2096989,2097999,2097999,2100999,2100999,2097999,2097999,2097999,2097999,2097000,2096997],
  [2082000,2091995,2092980,2092994,2087993,2089994,2090995,2091996,2091995,2091995,2092988,2092994,2094999,2097999,2097999,2094999,2094999,2094999,2094999,2094000,2093997,2093989],
  [2082000,2087979,2087993,2082992,2084993,2085994,2086995,2086994,2086994,2087987,2087993,2081000,2094999,2094999,2091999,2091999,2091999,2091999,2091000,2090997,2090989,2089994],
  [2082000,2082992,2077991,2079992,2080993,2081994,2081993,2081993,2082986,2082992,2075999,2077000,2091999,2082000,2082000,2082000,2082000,2082000,2082000,2082000,2082000,2077000],
  [2077991,2072990,2074991,2075992,2076993,2076992,2076992,2077985,2077991,2071998,2072000,2073000,2078000,2078000,2078000,2078000,2078000,2078000,2078000,2078000,2073000,2073000],
  [2068989,2070990,2071991,2072000,2072000,2072000,2072984,2072990,2067997,2067999,2068999,2070000,2074000,2074000,2074000,2074000,2074000,2074000,2074000,2068999,2068999,2068999],
  [2066989,2067990,2067999,2067999,2067999,2068983,2068989,2063996,2063998,2064998,2065999,2067000,2071000,2071000,2071000,2071000,2071000,2071000,2065999,2065999,2065999,2067000],
  [2063989,2063998,2063998,2063998,2064982,2064988,2059995,2059997,2060997,2061998,2062999,2064000,2068000,2068000,2068000,2068000,2068000,2062999,2062999,2062999,2064000,2064000],
  [2059997,2059997,2059997,2060981,2060987,2055994,2055996,2056996,2057997,2058998,2059999,2061000,2065000,2065000,2065000,2065000,2059999,2059999,2059999,2061000,2061000,2061000],
  [2055996,2055996,2056980,2056986,2051993,2051995,2052995,2053996,2054997,2055998,2056999,2058000,2062000,2062000,2062000,2056999,2056999,2056999,2058000,2058000,2058000,2058000],
  [2051995,2052979,2052985,2047992,2047994,2048994,2049995,2050996,2051997,2052998,2053999,2055000,2059000,2059000,2053999,2053999,2053999,2055000,2055000,2055000,2055000,2055000],
  [2048978,2048984,2043991,2043993,2044993,2045994,2046995,2047996,2048997,2049998,2050999,2051995,2056000,2050999,2050999,2050999,2052000,2052000,2052000,2052000,2052000,2052000]]
theorem rightEdges : check true right 33 = true := by decide
theorem rightRow47 : paid right 30 d47 = true := by decide
theorem rightRow48 : paid right 29 d48 = true := by decide
theorem rightRow49 : paid right 28 d49 = true := by decide
theorem rightLeg {k h t d : Nat} (p : Can true t k h) (j : k < 22) (first : 47 ≤ d)
    (a : d = 47 → h ≤ d47.getD k 0) (b : d = 48 → h ≤ d48.getD k 0)
    (c : 49 ≤ d → h ≤ d49.getD k 0) : 78 ≤ d+t := by
  by_cases x : d = 47
  · have z := exclude rightEdges p j (a x) (n:=30) (by decide) rightRow47
    omega
  by_cases y : d = 48
  · have z := exclude rightEdges p j (b y) (n:=29) (by decide) rightRow48
    omega
  have z := exclude rightEdges p j (c (by omega)) (n:=28) (by decide) rightRow49
  omega
-- Local inequalities of the geometric split. The source-map argument
-- establishes which of these hypotheses applies, not equality of suffixes.
theorem pillar {x y : Int} (left : x ≤ 3836) (right : 3852 ≤ y) :
    5 < y-x := by omega
theorem low {h v : Int} (below : h ≤ 2082) (endStep : v ≤ h+5+1) :
    v ≤ 2104-16 := by omega
theorem high {h v : Int} (over : 2128 ≤ h) (rest : h ≤ v+8) :
    2118 ≤ v := by omega
theorem cross {h u v w : Nat}
    (first : 2088000 ≤ h) (monotone : h ≤ u) (below : v ≤ 2088000)
    (monotone2 : u ≤ w) : v ≤ w := by omega
theorem later {h : Nat} (early : 2128000-16000 ≤ h) :
    2104000+1000 ≤ h := by omega

-- H is physical height. L and R are nondecreasing *upper paths* over
-- the same list of edge labels. They need not be playable motions.
theorem eitherBoard (N : Nat) (H L R : Nat → Nat) (X Y : Nat → Prop)
    (a : H 0 ≤ L 0) (b : H 0 ≤ R 0)
    (lm : ∀ i j, i ≤ j → j ≤ N → L i ≤ L j)
    (rm : ∀ i j, i ≤ j → j ≤ N → R i ≤ R j)
    (leftStep : ∀ i, i < N → H i ≤ L i →
      H (i+1) ≤ L (i+1) ∨ (Y i ∧ L i < 2118000))
    (rightStep : ∀ i, i < N → H i ≤ R i →
      H (i+1) ≤ R (i+1) ∨ (X i ∧ 2088000 ≤ H i ∧ R i < 2105000))
    (footY : ∀ i, i < N → Y i → 2112000 ≤ H i)
    (cut : ∀ i j, i < j → j < N → X i → Y j →
        (∃ t, t ≤ j ∧ 2118000 ≤ H t) ∨ (∃ t, i < t ∧ t ≤ j ∧ H t ≤ 2088000)) :
    H N ≤ L N ∨ H N ≤ R N := by
  have loseL (n : Nat) (z : n ≤ N) (bad : ¬ ∀ t, t ≤ n → H t ≤ L t) :
      ∃ j, j < n ∧ Y j ∧ (∀ t, t ≤ j → H t < 2118000) := by
    induction n with
    | zero =>
      exfalso; apply bad; intro t u
      have : t = 0 := by omega
      subst t; exact a
    | succ i ih =>
      by_cases prev : ∀ t, t ≤ i → H t ≤ L t
      · rcases leftStep i z (prev i (by omega)) with ok | ⟨g,v⟩
        · exfalso; apply bad; intro t u
          by_cases o : t ≤ i
          · exact prev t o
          · have : t = i+1 := by omega
            subst t; exact ok
        · refine ⟨i,by omega,g,?_⟩
          intro t u
          exact Nat.lt_of_le_of_lt (Nat.le_trans (prev t u) (lm t i u (by omega))) v
      · obtain ⟨j,f,g,x⟩ := ih (by omega) prev
        exact ⟨j,by omega,g,x⟩
  have loseR (n : Nat) (z : n ≤ N) (bad : R n < H n) :
      ∃ i, i < n ∧ X i ∧ 2088000 ≤ R i ∧ (∀ t, i < t → t ≤ n → 2088000 < H t) := by
    induction n with
    | zero => omega
    | succ i ih =>
      by_cases lim : R i < H i
      · obtain ⟨j,f,g,v,p⟩ := ih (by omega) lim
        refine ⟨j,by omega,g,v,?_⟩
        intro t x y
        by_cases d : t ≤ i
        · exact p t x d
        · have := rm j (i+1) (by omega) z
          have : t = i+1 := by omega
          subst t; omega
      · rcases rightStep i z (by omega) with ok | ⟨g,v,_⟩
        · omega
        refine ⟨i,by omega,g,by omega,?_⟩
        intro t x y
        have := rm i (i+1) (by omega) z
        have : t = i+1 := by omega
        subst t; omega
  by_cases ok : H N ≤ L N
  · exact Or.inl ok
  obtain ⟨j,f,y,x⟩ := loseL N (by omega) (fun p => ok (p N (by omega)))
  have onR : H j ≤ R j := by
    by_cases h : R j < H j
    · obtain ⟨i,v,u,_,p⟩ := loseR j (by omega) h
      rcases cut i j v f u y with ⟨t,q,g⟩ | ⟨t,k,q,g⟩
      · have := x t q; omega
      · have := p t k q; omega
    · omega
  have run (n : Nat) (v : j ≤ n) (q : n ≤ N) : H n ≤ R n := by
    induction n with
    | zero => have : j = 0 := by omega
              subst j; exact onR
    | succ i ih =>
      by_cases h : j ≤ i
      · rcases rightStep i q (ih h (by omega)) with a0 | ⟨_,_,l⟩
        · exact a0
        · have := footY j f y
          have := rm j i h (by omega)
          omega
      · have : j = i+1 := by omega
        subst j; exact onR
  exact Or.inr (run N (by omega) (by omega))
theorem holding {h v : Nat} (hi : 2118000 ≤ h) (steady : h ≤ v) :
    2118000 ≤ v := by omega
theorem combined {k h t d : Nat} (p : Can false t k h ∨ Can true t k h)
    (j : k < 22) (first : 47 ≤ d)
    (a : d = 47 → h ≤ d47.getD k 0) (b : d = 48 → h ≤ d48.getD k 0)
    (c : 49 ≤ d → h ≤ d49.getD k 0) : 158 ≤ d+t+80 := by
  rcases p with p | p
  · have q := leftLeg p j first a b c; omega
  · have q := rightLeg p j first a b c; omega

-- After the last horizontal supply in 9b. A small-height floor is
-- included at each step, not just at the first.
theorem path (w : Bool) (N : Nat) (y k a : Nat → Nat)
    (pass : ∀ i, i < N → (k (i+1), a i) ∈ edges (k i))
    (limit : ∀ i, i < N → y (i+1) ≤ flight w (a i) (y i))
    (roof : 2187000 ≤ y N) : Can w N (k 0) (y 0) := by
  have finish (m i : Nat) (h : i+m=N) : Can w m (k i) (y i) := by
    induction m generalizing i with
    | zero =>
      have : i=N := by omega
      subst i
      exact Can.done roof
    | succ m ih =>
      exact Can.more (pass i (by omega)) (limit i (by omega)) (ih (i+1) (by omega))
  exact finish N 0 (by omega)

theorem room9b (N : Nat) (H L R k a : Nat → Nat) (X Y : Nat → Prop)
    (entry : H 0 = L 0 ∧ H 0 = R 0)
    (pass : ∀ i, i < N → (k (i+1), a i) ∈ edges (k i))
    (l : ∀ i, i < N → L (i+1) ≤ flight false (a i) (L i))
    (r : ∀ i, i < N → R (i+1) ≤ flight true (a i) (R i))
    (lm : ∀ i j, i ≤ j → j ≤ N → L i ≤ L j)
    (rm : ∀ i j, i ≤ j → j ≤ N → R i ≤ R j)
    (leftStep : ∀ i, i < N → H i ≤ L i →
      H (i+1) ≤ L (i+1) ∨ (Y i ∧ L i < 2118000))
    (rightStep : ∀ i, i < N → H i ≤ R i →
      H (i+1) ≤ R (i+1) ∨ (X i ∧ 2088000 ≤ H i ∧ R i < 2105000))
    (footY : ∀ i, i < N → Y i → 2112000 ≤ H i)
    (cut : ∀ i j, i < j → j < N → X i → Y j →
        (∃ t, t ≤ j ∧ 2118000 ≤ H t) ∨ (∃ t, i < t ∧ t ≤ j ∧ H t ≤ 2088000))
    (roof : 2187000 ≤ H N)
    {d : Nat} (key : k 0 < 22) (first : 47 ≤ d)
    (p : d = 47 → H 0 ≤ d47.getD (k 0) 0) (q : d = 48 → H 0 ≤ d48.getD (k 0) 0)
    (s : 49 ≤ d → H 0 ≤ d49.getD (k 0) 0) : 158 ≤ d+N+80 := by
  apply combined _ key first p q s
  rcases eitherBoard N H L R X Y (by omega) (by omega) lm rm leftStep rightStep footY cut with h | h
  · left
    rw [entry.1]
    exact path false N L k a pass l (Nat.le_trans roof h)
  · right
    rw [entry.2]
    exact path true N R k a pass r (Nat.le_trans roof h)

def stride (h : Nat) :=
  let j := max 2134000 h
  max j (max (gift j 2141000 (min 2161000 (j+1000)))
    (gift j 2154000 (min 2161000 (j+7000)))) + 4001
def best : Nat → Nat
  | 0 => 2134000
  | n+1 => stride (best n)
theorem advance {x y : Nat} (e : x ≤ y) : stride x ≤ stride y := by
  have u := both (Nat.le_refl 2134000) e
  unfold stride; dsimp only
  apply Nat.add_le_add_right
  exact both u (both (rise _ u (inc 2160000 1000 u)) (rise _ u (inc 2160000 7000 u)))
theorem larger (n : Nat) : best n ≤ best (n+1) := by
  change best n ≤ stride (best n)
  unfold stride; dsimp only; omega
theorem eleven : best 11 < 2187000 := by decide
theorem dry {h : Nat → Nat} {n : Nat} (s : h 0 ≤ 2134000)
    (next : ∀ i, i < n → h (i+1) ≤ stride (h i))
    (goal : 2187000 ≤ h n) : 10 ≤ n-2 := by
  have dom (i : Nat) (bound : i ≤ n) : h i ≤ best i := by
    induction i with
    | zero => exact s
    | succ i ih =>
      exact Nat.le_trans (next i bound) (advance (ih (by omega)))
  have inc2 (k : Nat) (a : n ≤ k) : best n ≤ best k := by
    induction k with
    | zero => have e : n = 0 := by omega
              rw [e]
              exact Nat.le_refl _
    | succ k ih =>
      by_cases t : n = k+1
      · rw [t]
        exact Nat.le_refl _
      · exact Nat.le_trans (ih (by omega)) (larger k)
  by_cases u : n ≤ 11
  · exact False.elim (Nat.not_le_of_lt eleven
      (Nat.le_trans goal (Nat.le_trans (dom n (Nat.le_refl n)) (inc2 11 u))))
  · omega

-- The abstract state includes direction for a live dash, or a fall band,
-- never the two unrelated indices at the same address.
theorem dashSlot {q d : Nat} (a : 25 ≤ q) (b : q ≤ 34)
    (e : d=1 ∨ d=2) :
    let j := 145 + (d-1)*10+(q-25)
    145 ≤ j ∧ j < 165 ∧ 25 + (j-145)%10 = q ∧ 1+(j-145)/10=d := by
  dsimp only; omega
theorem fallSlot {q v z : Nat} (a : q < 2) (b : v > 0)
    (c : v ≤ 240) (e : z < 4) :
    let j := 165+8*((v-1)/40)+2*z+q
    165 ≤ j ∧ j < 213 ∧ (j-165)%2=q ∧ (j-165)/8=(v-1)/40 ∧
    ((j-165)%8)/2=z := by dsimp only; omega
theorem gate {d j n : Nat} (late : n < d+46) (crossing : d < j)
    (remainder : j+45 ≤ n) : False := by omega
theorem cover {A B : Type} (real : Nat → A) (paid : Nat → B → Prop) (has : A → B → Prop)
    (first : ∃ b, paid 0 b ∧ has (real 0) b)
    (next : ∀ t b, paid t b → has (real t) b →
      ∃ q, paid (t+1) q ∧ has (real (t+1)) q)
    (n : Nat) : ∃ b, paid n b ∧ has (real n) b := by
  induction n with
  | zero => exact first
  | succ t ih =>
    obtain ⟨b,e,r⟩ := ih
    exact next t b e r
theorem road {a b : Nat} (case0 :
    (158 ≤ a ∧ 178 ≤ b) ∨ (162 ≤ a ∧ 174 ≤ b)) :
    336 ≤ a+b := by omega
theorem reset {a : Nat} (alt :
    28-2+76+45+40 ≤ a ∨ 2*40+102 ≤ a ∨ 3*37+102 ≤ a) :
    179 ≤ a := by omega
theorem fullEast {n : Nat} (paths :
    1281+336+292+47 ≤ n ∨ 1281+336+370 ≤ n ∨ 1281+158+521 ≤ n) :
    1956 ≤ n := by omega
theorem fullWest {n : Nat} (paths : 1440+121+513 ≤ n ∨ 1440+135+148+345 ≤ n) :
    2068 ≤ n := by omega
theorem gap : 1956*17=33252 ∧ 2068*17=35156 ∧ 2887-1956=931 := by decide

#print axioms rise
#print axioms bonuses
#print axioms shelfMono
#print axioms portMono
#print axioms fly
#print axioms demand
#print axioms exclude
#print axioms leftEdges
#print axioms leftRow47
#print axioms leftRow48
#print axioms leftRow49
#print axioms leftLeg
#print axioms rightEdges
#print axioms rightRow47
#print axioms rightRow48
#print axioms rightRow49
#print axioms rightLeg
#print axioms pillar
#print axioms low
#print axioms high
#print axioms cross
#print axioms later
#print axioms eitherBoard
#print axioms holding
#print axioms combined
#print axioms path
#print axioms room9b
#print axioms advance
#print axioms larger
#print axioms eleven
#print axioms dry
#print axioms dashSlot
#print axioms fallSlot
#print axioms gate
#print axioms cover
#print axioms road
#print axioms reset
#print axioms fullEast
#print axioms fullWest
#print axioms gap
end Hem
