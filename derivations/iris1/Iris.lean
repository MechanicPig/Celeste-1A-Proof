import Init
set_option maxHeartbeats 30000000
set_option maxRecDepth 12000
namespace Iris

-- A path may have several representatives. We do not equate the time-to-go.
inductive Finishes {A : Type} (step : A → A → Prop) (goal : A → Prop) : A → Prop
 | last {a : A} : goal a → Finishes step goal a
 | earlier {a b : A} : step a b → Finishes step goal b → Finishes step goal a

theorem pull {A : Type} {s : A → A → Prop} {g keep : A → Prop}
    (last : ∀ i, g i → keep i)
    (closed : ∀ i j, s i j → keep j → keep i)
    {i} (h : Finishes s g i) : keep i := by
  induction h with
  | last z => exact last _ z
  | earlier edge _ ih => exact closed _ _ edge ih

theorem transfer {A B : Type} {p : A → A → Prop} {s : B → B → Prop}
    {target : A → Prop} {goal : B → Prop} (covers : A → B → Prop)
    (base : ∀ a b, covers a b → target a → goal b)
    (advance : ∀ a a' b, covers a b → p a a' →
      ∃ b', s b b' ∧ covers a' b')
    {a b} (done : Finishes p target a) (cur : covers a b) :
    Finishes s goal b := by
  induction done generalizing b with
  | last g => exact Finishes.last (base _ b cur g)
  | earlier e _ ih =>
    obtain ⟨w,edge,c⟩ := advance _ _ b cur e
    exact Finishes.earlier edge (ih c)

theorem guard {A B O : Type} {s : B → B → Prop} {g keep : B → Prop}
    {physical : A → O} {visible : B → O} (covers : A → B → Prop)
    (same : ∀ a b, covers a b → physical a = visible b)
    (last : ∀ i, g i → keep i) (closed : ∀ i j, s i j → keep j → keep i)
    {a b} (c : covers a b) (h : Finishes s g b) :
    ∃ j, keep j ∧ visible j = physical a :=
  ⟨b,pull last closed h,(same _ _ c).symm⟩

-- Integer units. One millionth of a pixel is S; S = 60*2^149
-- clears any binary32/60 denominator. No rounding down of physical evidence.
abbrev S : Int := 42817430781178796431748579083484854091482398720
theorem scaleCheck : S = 60 * 2^149 := by decide

def fee : Nat → Int
 | 0 => 0
 | n+1 => fee n + n + 9

inductive Err : Nat → Int → Prop
 | start : Err 0 0
 | next {n : Nat} {e h : Int} : Err n e →
      -((n:Int)+9)*S ≤ h → h ≤ ((n:Int)+9)*S → Err (n+1) (e+h)

theorem sumErr {n : Nat} {e : Int} (z : Err n e) :
    -(fee n)*S ≤ e ∧ e ≤ fee n*S := by
  induction z with
  | start => simp [fee]
  | next _ l r ih => simp only [fee,S] at *; omega

theorem feeCheck : fee 50 = 1675 ∧ fee 15 = 240 ∧ fee 7 = 84 := by decide

-- A half-diagonal is represented by 1414214 millionths; an ordinary
-- 7.5 speed increment gives 125000 millionths. No sampled input here.
theorem pitchCheck : ∀ a : Fin 30,
    let r := (1414214 * ((a.val : Int) + 1)) % 125000
    2424 ≤ r ∧ r ≤ 125000-2424 := by decide

theorem pitch {k m : Int} (h : 1 ≤ k) (h' : k ≤ 30) :
    125000*m - 1414214*k ≤ -2424 ∨ 2424 ≤ 125000*m - 1414214*k := by
  have p := pitchCheck ⟨(k-1).toNat,by omega⟩
  have kp : (((k-1).toNat : Int)+1) = k := by omega
  dsimp only at p
  rw [kp] at p
  by_cases u : m ≤ 1414214*k / 125000
  · left; omega
  · right; omega

theorem upperPitch {k m e y : Int}
    (h : 1 ≤ k) (h' : k ≤ 30) (w : Err 50 e)
    (eq : y = (125000*m - 1414214*k)*S + e)
    (g : 79500000*S ≤ y) : 79500749*S ≤ y := by
  have l := sumErr w
  rw [feeCheck.1] at l
  have r := pitch (m:=m-636) h h'
  simp only [S] at *
  omega

-- The seven updates inclusive of the launch at 44 carry at least
-- 7*52.5 - (1+...+6)*15 = 52.5 px/s summed rising velocities.
theorem stopped {y e : Int} (w : Err 7 e)
    (cash : y ≤ 80000000*S - 875000*S + e)
    (ground : 79500000*S ≤ y) : False := by
  have p := sumErr w
  rw [feeCheck.2.2] at p
  simp only [S] at *
  omega

theorem slideDeadline {slide jump refill : Nat}
    (first : 35 ≤ slide) (later : slide < jump)
    (recharge : jump+7 ≤ refill) (limit : refill ≤ 42) : False := by omega

theorem oneShort {x : Int} (h : x ≤ 241) : x+4+3 ≤ 248 := by omega
theorem probeStrictCheck :
   53+3 = 56 ∧ 54+3 > 56 ∧ 54+1 ≤ 56 ∧ 53+1 ≤ 56 := by decide
theorem sumRiseCheck : 12*1750000 + 1500000 + 2*1750000 = 26000000 := by decide

theorem lastDrop {z y e : Int} (z0 : 79500749*S ≤ z) (a : Err 15 e)
    (rise : z-y ≤ 26000000*S+e) : 53500509*S ≤ y := by
  have p := sumErr a
  rw [feeCheck.2.1] at p
  simp only [S] at *
  omega

theorem noEarly {k m e f z y p q : Int}
    (pos : 1 ≤ k) (lim : k ≤ 30)
    (t : Err 50 e) (u : Err 15 f)
    (land : z = (125000*m-1414214*k)*S + e)
    (ground : 79500000*S ≤ z) (rise : z-y ≤ 26000000*S+f)
    (credit : y ≤ p*1000000*S+500000*S)
    (site : p = 53 ∨ p = 54) (following : q = 53 ∨ q = 54)
    (snap : p = 54 → q = 56) : False := by
  have b := lastDrop (upperPitch pos lim t land ground) u rise
  simp only [S] at *
  omega

theorem sumCheck :
    80 + 40 = 120 ∧ 120*17 = 2040 ∧
    120+119+207+105+128 = 679 ∧ 679+708 = 1387 ∧
    1387+755 = 2142 ∧ 1387+791 = 2178 ∧
    2142*17 = 36414 ∧ 2178*17 = 37026 ∧
    2887-2142 = 745 ∧ 2178 < 2357 := by decide
theorem charge {a b c f g h i j : Nat}
    (body : 80 ≤ a) (cam : 40 ≤ b)
    (two : 119 ≤ c) (threeFour : 207 ≤ f) (low : 105 ≤ g)
    (five : 128 ≤ h) (mid : 708 ≤ i) (tail : 755 ≤ j) :
    2142 ≤ (a+b)+c+f+g+h+i+j := by omega

#print axioms pull
#print axioms transfer
#print axioms guard
#print axioms scaleCheck
#print axioms sumErr
#print axioms feeCheck
#print axioms pitchCheck
#print axioms pitch
#print axioms upperPitch
#print axioms stopped
#print axioms slideDeadline
#print axioms oneShort
#print axioms probeStrictCheck
#print axioms sumRiseCheck
#print axioms lastDrop
#print axioms noEarly
#print axioms sumCheck
#print axioms charge
end Iris
