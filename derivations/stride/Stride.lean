import Init
set_option maxHeartbeats 50000000
set_option maxRecDepth 60000
namespace Stride

-- The spatial lattice's proof interface: for an arbitrary representation
-- relation, only one-way coverage of successors is needed. The C++ checker
-- enumerates the images; C# -> these images is the accompanying audit.
inductive Walk {S : Type} (step : S → S → Prop) (beginAt : S → Prop) : Nat → S → Prop where
  | first {s} : beginAt s → Walk step beginAt 0 s
  | next {i s t} : Walk step beginAt i s → step s t → Walk step beginAt (i+1) t

theorem cutoff {S : Type} {step : S → S → Prop} {initial : S → Prop}
    (inside : Nat → S → Prop) (finish : S → Prop) (last : Nat)
    (start : ∀ s, initial s → inside 0 s)
    (cover : ∀ i s t, i < last → inside i s → step s t → inside (i+1) t)
    (reject : ∀ i s, i ≤ last → inside i s → ¬finish s)
    {n s} (run : Walk step initial n s) (done : finish s) : last < n := by
  have inv : ∀ {t y}, Walk step initial t y → t ≤ last → inside t y := by
    intro t y route
    induction route with
    | first root => exact fun _ => start _ root
    | next _ e ih => exact fun h => cover _ _ _ (by omega) (ih (by omega)) e
  exact Nat.lt_of_not_le fun h => reject _ _ h (inv run h) done

-- Free X movement inverse in units of 1/1000 px/s. This allows
-- both half remainders as well as an extra 1/1000 in the integrator.
theorem inverseSpeed (u dx marked : Nat)
    (motion : u ≤ 60000 * (dx+1) + 60) (marker : marked*1000 ≤ 1201*u) :
    marked ≤ 73000*(dx+1) := by omega

def plate (h : Nat) :=
  if 473000 ≤ h then max h (min (h+7000) 482000)
  else if 461000 ≤ h then max h (min (h+1000) 482000) else h
theorem mono {x y : Nat} (h : x ≤ y) : plate x ≤ plate y := by
  unfold plate
  split <;> split <;> try omega
  all_goals split <;> try omega
  all_goals split <;> omega
def gain (n : Nat) := if n < 11 then 3000 else 4001
inductive Track : Nat → Nat → Nat → Prop where
  | start {h} : h ≤ 394000 → Track 0 0 h
  | carried {n a h y} : Track n a h → y ≤ h + 1000 → Track n (a+1) y
  | body {n a h y} : Track n a h → y ≤ plate h + gain n → Track (n+1) a y

-- DATA
def tab : List (List Nat) := [
  [394000, 395000, 396000, 397000, 398000, 399000, 400000, 401000, 402000, 403000, 404000, 405000, 406000, 407000, 408000, 409000, 410000],
  [397000, 398000, 399000, 400000, 401000, 402000, 403000, 404000, 405000, 406000, 407000, 408000, 409000, 410000, 411000, 412000, 413000],
  [400000, 401000, 402000, 403000, 404000, 405000, 406000, 407000, 408000, 409000, 410000, 411000, 412000, 413000, 414000, 415000, 416000],
  [403000, 404000, 405000, 406000, 407000, 408000, 409000, 410000, 411000, 412000, 413000, 414000, 415000, 416000, 417000, 418000, 419000],
  [406000, 407000, 408000, 409000, 410000, 411000, 412000, 413000, 414000, 415000, 416000, 417000, 418000, 419000, 420000, 421000, 422000],
  [409000, 410000, 411000, 412000, 413000, 414000, 415000, 416000, 417000, 418000, 419000, 420000, 421000, 422000, 423000, 424000, 425000],
  [412000, 413000, 414000, 415000, 416000, 417000, 418000, 419000, 420000, 421000, 422000, 423000, 424000, 425000, 426000, 427000, 428000],
  [415000, 416000, 417000, 418000, 419000, 420000, 421000, 422000, 423000, 424000, 425000, 426000, 427000, 428000, 429000, 430000, 431000],
  [418000, 419000, 420000, 421000, 422000, 423000, 424000, 425000, 426000, 427000, 428000, 429000, 430000, 431000, 432000, 433000, 434000],
  [421000, 422000, 423000, 424000, 425000, 426000, 427000, 428000, 429000, 430000, 431000, 432000, 433000, 434000, 435000, 436000, 437000],
  [424000, 425000, 426000, 427000, 428000, 429000, 430000, 431000, 432000, 433000, 434000, 435000, 436000, 437000, 438000, 439000, 440000],
  [427000, 428000, 429000, 430000, 431000, 432000, 433000, 434000, 435000, 436000, 437000, 438000, 439000, 440000, 441000, 442000, 443000],
  [431001, 432001, 433001, 434001, 435001, 436001, 437001, 438001, 439001, 440001, 441001, 442001, 443001, 444001, 445001, 446001, 447001],
  [435002, 436002, 437002, 438002, 439002, 440002, 441002, 442002, 443002, 444002, 445002, 446002, 447002, 448002, 449002, 450002, 451002],
  [439003, 440003, 441003, 442003, 443003, 444003, 445003, 446003, 447003, 448003, 449003, 450003, 451003, 452003, 453003, 454003, 455003],
  [443004, 444004, 445004, 446004, 447004, 448004, 449004, 450004, 451004, 452004, 453004, 454004, 455004, 456004, 457004, 458004, 459004],
  [447005, 448005, 449005, 450005, 451005, 452005, 453005, 454005, 455005, 456005, 457005, 458005, 459005, 460005, 461005, 462005, 463005],
  [451006, 452006, 453006, 454006, 455006, 456006, 457006, 458006, 459006, 460006, 461006, 462006, 463006, 464006, 466006, 467006, 468006],
  [455007, 456007, 457007, 458007, 459007, 460007, 461007, 462007, 463007, 464007, 466007, 467007, 468007, 469007, 471007, 472007, 473007],
  [459008, 460008, 461008, 462008, 463008, 464008, 466008, 467008, 468008, 469008, 471008, 472008, 473008, 474008, 476008, 477008, 484008],
  [463009, 464009, 466009, 467009, 468009, 469009, 471009, 472009, 473009, 474009, 476009, 477009, 484009, 485009, 486009, 487009, 488009],
  [468010, 469010, 471010, 472010, 473010, 474010, 476010, 477010, 484010, 485010, 486010, 487010, 488010, 489010, 490010, 491010, 492010],
  [473011, 474011, 476011, 477011, 484011, 485011, 486011, 487011, 488011, 489011, 490011, 491011, 492011, 493011, 494011, 495011, 496011],
  [484012, 485012, 486012, 487012, 488012, 489012, 490012, 491012, 492012, 493012, 494012, 495012, 496012, 497012, 498012, 499012, 500012],
  [488013, 489013, 490013, 491013, 492013, 493013, 494013, 495013, 496013, 497013, 498013, 499013, 500013, 501013, 502013, 503013, 504013],
  [492014, 493014, 494014, 495014, 496014, 497014, 498014, 499014, 500014, 501014, 502014, 503014, 504014, 505014, 506014, 507014, 508014],
  [496015, 497015, 498015, 499015, 500015, 501015, 502015, 503015, 504015, 505015, 506015, 507015, 508015, 509015, 510015, 511015, 512015],
  [500016, 501016, 502016, 503016, 504016, 505016, 506016, 507016, 508016, 509016, 510016, 511016, 512016, 513016, 514016, 515016, 516016],
  [504017, 505017, 506017, 507017, 508017, 509017, 510017, 511017, 512017, 513017, 514017, 515017, 516017, 517017, 518017, 519017, 520017],
  [508018, 509018, 510018, 511018, 512018, 513018, 514018, 515018, 516018, 517018, 518018, 519018, 520018, 521018, 522018, 523018, 524018],
  [512019, 513019, 514019, 515019, 516019, 517019, 518019, 519019, 520019, 521019, 522019, 523019, 524019, 525019, 526019, 527019, 528019],
  [516020, 517020, 518020, 519020, 520020, 521020, 522020, 523020, 524020, 525020, 526020, 527020, 528020, 529020, 530020, 531020, 532020],
  [520021, 521021, 522021, 523021, 524021, 525021, 526021, 527021, 528021, 529021, 530021, 531021, 532021, 533021, 534021, 535021, 536021],
  [524022, 525022, 526022, 527022, 528022, 529022, 530022, 531022, 532022, 533022, 534022, 535022, 536022, 537022, 538022, 539022, 540022],
  [528023, 529023, 530023, 531023, 532023, 533023, 534023, 535023, 536023, 537023, 538023, 539023, 540023, 541023, 542023, 543023, 544023]]
def stroke : List Nat := [0, 0, 0, 1, 2, 3, 4, 5, 7, 9, 11, 13, 15, 18, 21, 23, 26, 30, 33, 36, 40, 44, 47, 51, 55, 59, 63, 68, 72, 76, 80]
-- END
def get (t a : Nat) := (tab.getD t []).getD a 0
theorem cells : (List.range 35).all (fun t => (List.range 17).all fun a =>
    decide (get t a < 547000) &&
    decide (a < 16 → get t a + 1000 ≤ get t (a+1)) &&
    decide (t < 34 → plate (get t a) + gain t ≤ get (t+1) a)) = true := by decide
theorem four {n a h : Nat} (q : Track n a h) (credit : a ≤ 16) (done : 547000 ≤ h) : 35 ≤ n := by
  have all (i j : Nat) (l : i ≤ 34) (b : j ≤ 16) :=
    (Bool.and_eq_true _ _).mp (List.all_eq_true.mp
      (List.all_eq_true.mp cells i (List.mem_range.mpr (by omega))) j (List.mem_range.mpr (by omega)))
  have upper : ∀ {t k y}, Track t k y → t ≤ 34 → k ≤ 16 → y ≤ get t k := by
    intro t k y path
    induction path with
    | start z => exact fun _ _ => Nat.le_trans z (by decide)
    | carried prev step ih =>
      intro i j
      have p := of_decide_eq_true ((Bool.and_eq_true _ _).mp (all _ _ i (Nat.le_of_succ_le j)).1).2
      exact Nat.le_trans step (Nat.le_trans (Nat.add_le_add_right (ih i (Nat.le_of_succ_le j)) _) (p (by omega)))
    | body prev step ih =>
      intro i j
      have p := of_decide_eq_true (all _ _ (Nat.le_of_succ_le i) j).2
      exact Nat.le_trans step (Nat.le_trans (Nat.add_le_add_right (mono (ih (Nat.le_of_succ_le i) j)) _) (p (by omega)))
  apply Nat.le_of_not_lt
  intro l
  have p := of_decide_eq_true ((Bool.and_eq_true _ _).mp (all n a (by omega) credit).1).1
  exact Nat.not_lt_of_le (Nat.le_trans done (upper q (by omega) credit)) p

-- 5: not a free car already in its highest position PLUS an entire
-- future stroke. Last supplier is at j, plus at most 14 callbacks.
def D (t : Nat) := stroke.getD (min 30 (t-6-3)) 0
def ride (n j : Nat) := 766 + D (j+14) + min 10 (D j) + 5*(n-j+1) + 17
theorem late : (List.range 44).all (fun i => decide (ride 50 (i+7) < 1019)) = true := by decide
theorem five (n : Nat) (alt : 1019000 ≤ 766000+4001*n+17000 ∨
    ∃ j, 7 ≤ j ∧ j ≤ n ∧ 1019 ≤ ride n j) : 51 ≤ n := by
  apply Nat.le_of_not_lt
  intro l
  rcases alt with a|⟨j,j0,j1,g⟩
  · omega
  · have m := of_decide_eq_true (List.all_eq_true.mp late (j-7) (List.mem_range.mpr (by omega)))
    rw [Nat.sub_add_cancel j0] at m
    unfold ride at m g
    omega

theorem departure : 394+11*3 < 446 ∧ 482000+8000+12*4001 < 547000 ∧
    50+3 < 30+28 ∧ min (3*40) (4*37) ≥ 51-2+40+28 ∧
    741+4*3+3*2 < 760 ∧ 1108+2+5 < 1124 ∧ 1056+67 < 1124 := by decide

def price (n reload : Nat) := min (3*37) (min (n-2+40) reload)
theorem sixPrices :
    price 52 (52-2+40) + price 50 104 + price 55 112 +
    price 35 91 + price 51 111 + min (51-2+40) (min 117 120) = 522 := by decide
theorem chapter (p m j k : Nat) (head : 522 ≤ p) (middle : 490 ≤ m)
    (link : 135 ≤ j) (endBill : 382 ≤ k) :
    1529 ≤ p+m+j+k ∧ (493 ≤ k → 1640 ≤ p+m+j+k) := by omega
theorem units : 1529*17=25993 ∧ 2887*17=49079 := by decide
end Stride
#print axioms Stride.cutoff
#print axioms Stride.inverseSpeed
#print axioms Stride.four
#print axioms Stride.five
#print axioms Stride.sixPrices
#print axioms Stride.chapter
