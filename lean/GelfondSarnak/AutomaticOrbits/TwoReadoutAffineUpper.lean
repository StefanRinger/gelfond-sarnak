import GelfondSarnak.AutomaticOrbits.TwoReadoutUpper
import GelfondSarnak.AutomaticOrbits.TwoReadoutOriginalUpper
import GelfondSarnak.Local.AffineEpsilonMoment
import GelfondSarnak.Local.AffineEpsilonInitialMeasure

/-!
# The affine upper stage for two readouts at a smaller epsilon

Paper, `integer-fixed.tex` for `s = 1`: "Use the tree for the single model, making all
its upper windows affine". In degree one there is a single stage; its laws are the original
`Q^200` affine laws (`Local.selectedAffineOriginalLaw`), its population is the original upper
population, and the perturbation vanishes ("In degree one it vanishes"). The draw of a window
serves both readouts of the window (`two_population_twist_list`).

Adapted copies (two readouts instead of one digit weight) of `Local.affine_upper_step_atEpsilon`,
`Local.affine_upper_family_atEpsilon`, `Local.eventually_affine_upper_atEpsilon`,
`Local.eventually_affine_moment_atEpsilon`, `Local.affineTerminalValueAtEpsilon_*` and
`Local.affine_target_initial_integral_atEpsilon`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Classical MeasureTheory
open scoped BigOperators

namespace GelfondSarnak.AutomaticOrbits
open Parameters Targets Probability Filter Local

/-! ## Terminal values -/

/-- The terminal two-readout pool value after the single affine stage. -/
def affineTwoTerminalValue {shape : LocalShape} (fixed : LocalFixed shape)
    {epsilon N : ℝ} (hN : 1 ≤ N) (grid : LocalGrid fixed epsilon N) (c d : ℕ)
    (tableC tableD : OriginalWindowIndex shape → ℕ → ℂ) (datum : LocalDatum shape)
    (shiftC shiftD : LocalLabel shape → ℝ) {a : ℕ}
    (draw : DrawSamples (localRadix fixed epsilon N ^ 200) a)
    (y : UpperUniformPool (affinePoolLengthAtEpsilon fixed epsilon N)) : ℝ :=
  ‖(upperUniformLaw (affinePoolLengthAtEpsilon fixed epsilon N)
      (affinePoolLengthAtEpsilon_pos fixed epsilon hN)).complex
    (fun x => upperCopyProduct (expandedUpperCopies affineInitialCopy 1 (drawVector draw))
      (fun z => ∏ j ∈ originalLowerWindows grid,
        twoReadoutWindowFunction fixed epsilon N c d tableC tableD datum shiftC shiftD j z)
      (((affineOriginalState datum).fix 1 ((y 1).val : ℤ)).eval
        (upperPoolInput (affinePoolLengthAtEpsilon fixed epsilon N) x)))‖

/-- The terminal two-readout mean at an original outer integer, for independent pairs. -/
def affineTwoPairTerminal {shape : LocalShape} (fixed : LocalFixed shape)
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) (c d : ℕ)
    (tableC tableD : OriginalWindowIndex shape → ℕ → ℂ) (datum : LocalDatum shape)
    (shiftC shiftD : LocalLabel shape → ℝ) {a : ℕ}
    (pairs : Fin a → AffineOriginalDrawSample fixed epsilon N ×
      AffineOriginalDrawSample fixed epsilon N) (x : ℤ) : ℝ :=
  ‖intervalMean 0 (localInnerLength fixed epsilon N) (fun t =>
    upperCopyProduct (expandedUpperCopies affineInitialCopy 1 (fun i => drawDifference (pairs i)))
      (fun z => ∏ j ∈ originalLowerWindows grid,
        twoReadoutWindowFunction fixed epsilon N c d tableC tableD datum shiftC shiftD j z)
      (x + (datum.step : ℤ) * t))‖

theorem affineTwoPairTerminal_bounds {shape : LocalShape} (fixed : LocalFixed shape)
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) (c d : ℕ)
    (tableC tableD : OriginalWindowIndex shape → ℕ → ℂ)
    (hbound : ∀ j ∈ originalLowerWindows grid, ∀ v, v < localBaseRadix fixed epsilon N j.1.2.1 →
      ‖tableC j v‖ ≤ 1 ∧ ‖tableD j v‖ ≤ 1)
    (datum : LocalDatum shape) (shiftC shiftD : LocalLabel shape → ℝ) {a : ℕ}
    (pairs : Fin a → AffineOriginalDrawSample fixed epsilon N ×
      AffineOriginalDrawSample fixed epsilon N) (x : ℤ) :
    0 ≤ affineTwoPairTerminal fixed grid c d tableC tableD datum shiftC shiftD pairs x ∧
      affineTwoPairTerminal fixed grid c d tableC tableD datum shiftC shiftD pairs x ≤ 1 := by
  refine ⟨norm_nonneg _, ?_⟩
  apply norm_intervalMean_le
  intro t
  apply norm_upperCopyProduct_le_one
  intro z
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    (fun j hj => norm_twoReadoutWindow_le_one
      (fun i : OriginalWindowIndex shape => localBaseRadix fixed epsilon N i.1.2.1) c d tableC
      tableD _ _ _ j (localBaseRadix_pos_for_cells fixed epsilon N j.1.2.1) (hbound j hj) z)

/-- Copy of `Local.affineTerminalValueAtEpsilon_interval` for two readouts. -/
theorem affineTwoTerminalValue_interval {shape : LocalShape} (fixed : LocalFixed shape)
    {epsilon N : ℝ} (hN : 1 ≤ N) (grid : LocalGrid fixed epsilon N) (c d : ℕ)
    (tableC tableD : OriginalWindowIndex shape → ℕ → ℂ) (datum : LocalDatum shape)
    (shiftC shiftD : LocalLabel shape → ℝ) {a : ℕ}
    (draw : DrawSamples (localRadix fixed epsilon N ^ 200) a)
    (y : UpperUniformPool (affinePoolLengthAtEpsilon fixed epsilon N)) :
    affineTwoTerminalValue fixed hN grid c d tableC tableD datum shiftC shiftD draw y =
      affineTwoPairTerminal fixed grid c d tableC tableD datum shiftC shiftD
        (drawPairVector draw) ((y 1).val : ℤ) := by
  unfold affineTwoTerminalValue affineTwoPairTerminal
  simp_rw [affineOriginalState_fix_eval, drawVector_eq_pairVector]
  congr 1
  let length := affinePoolLengthAtEpsilon fixed epsilon N
  let hpos := affinePoolLengthAtEpsilon_pos fixed epsilon hN
  let V (t : ℤ) := upperCopyProduct
    (expandedUpperCopies affineInitialCopy 1 (fun i => drawDifference (drawPairVector draw i)))
    (fun z => ∏ j ∈ originalLowerWindows grid,
      twoReadoutWindowFunction fixed epsilon N c d tableC tableD datum shiftC shiftD j z)
    ((y 1).val + (datum.step : ℤ) * t)
  change (upperUniformLaw length hpos).complex (fun x => V ((x 0).val : ℤ)) =
    intervalMean 0 _ V
  rw [upperUniformLaw_coordinate_complex length hpos 0 (fun x => V (x.val : ℤ))]
  have hT : 0 < localInnerLength fixed epsilon N := hpos 0
  rw [intervalMean_eq_uniform 0 hT V]
  simp only [zero_add]
  rfl

/-- Copy of `Local.affineTerminalValueAtEpsilon_outer` for two readouts. -/
theorem affineTwoTerminalValue_outer {shape : LocalShape} (fixed : LocalFixed shape)
    {epsilon N : ℝ} (hN : 1 ≤ N) (grid : LocalGrid fixed epsilon N) (c d : ℕ)
    (tableC tableD : OriginalWindowIndex shape → ℕ → ℂ) (datum : LocalDatum shape)
    (shiftC shiftD : LocalLabel shape → ℝ) {a : ℕ}
    (draw : DrawSamples (localRadix fixed epsilon N ^ 200) a) :
    (upperUniformLaw (affinePoolLengthAtEpsilon fixed epsilon N)
        (affinePoolLengthAtEpsilon_pos fixed epsilon hN)).real
      (affineTwoTerminalValue fixed hN grid c d tableC tableD datum shiftC shiftD draw) =
    letI : Nonempty (Fin (localOuterLength N)) :=
      ⟨⟨0, affinePoolLengthAtEpsilon_pos fixed epsilon hN 1⟩⟩
    (FiniteLaw.uniform (Fin (localOuterLength N))).real
      (fun x => affineTwoPairTerminal fixed grid c d tableC tableD datum shiftC shiftD
        (drawPairVector draw) (x.val : ℤ)) := by
  have heq : affineTwoTerminalValue fixed hN grid c d tableC tableD datum shiftC shiftD draw =
      fun y => affineTwoPairTerminal fixed grid c d tableC tableD datum shiftC shiftD
        (drawPairVector draw) ((y 1).val : ℤ) :=
    funext (affineTwoTerminalValue_interval fixed hN grid c d tableC tableD datum shiftC shiftD
      draw)
  rw [heq]
  exact upperUniformLaw_coordinate_real (affinePoolLengthAtEpsilon fixed epsilon N)
    (affinePoolLengthAtEpsilon_pos fixed epsilon hN) (1 : Fin 2)
    (fun x => affineTwoPairTerminal fixed grid c d tableC tableD datum shiftC shiftD
      (drawPairVector draw) (x.val : ℤ))

/-- Copy of `Local.affineTerminalValueAtEpsilon_ofFn` for two readouts. -/
theorem affineTwoTerminalValue_ofFn {shape : LocalShape} (fixed : LocalFixed shape)
    {epsilon N : ℝ} (hN : 1 ≤ N) (grid : LocalGrid fixed epsilon N) (c d : ℕ)
    (tableC tableD : OriginalWindowIndex shape → ℕ → ℂ) (datum : LocalDatum shape)
    (shiftC shiftD : LocalLabel shape → ℝ) {a : ℕ}
    (family : Fin a → FiniteLaw (AffineOriginalDrawSample fixed epsilon N)) :
    (drawProductLaw (List.ofFn family)).real (fun draw =>
      (upperUniformLaw (affinePoolLengthAtEpsilon fixed epsilon N)
          (affinePoolLengthAtEpsilon_pos fixed epsilon hN)).real
        (affineTwoTerminalValue fixed hN grid c d tableC tableD datum shiftC shiftD draw)) =
    letI : Nonempty (Fin (localOuterLength N)) :=
      ⟨⟨0, affinePoolLengthAtEpsilon_pos fixed epsilon hN 1⟩⟩
    (FiniteLaw.independent (fun i => (family i).prod (family i))).real (fun pairs =>
      (FiniteLaw.uniform (Fin (localOuterLength N))).real
        (fun x => affineTwoPairTerminal fixed grid c d tableC tableD datum shiftC shiftD pairs
          (x.val : ℤ))) := by
  let _ : Nonempty (Fin (localOuterLength N)) :=
    ⟨⟨0, affinePoolLengthAtEpsilon_pos fixed epsilon hN 1⟩⟩
  let f (pairs : Fin a → AffineOriginalDrawSample fixed epsilon N ×
      AffineOriginalDrawSample fixed epsilon N) :=
    (FiniteLaw.uniform (Fin (localOuterLength N))).real
      (fun x => affineTwoPairTerminal fixed grid c d tableC tableD datum shiftC shiftD pairs
        (x.val : ℤ))
  rw [← drawProductLaw_ofFn_real family f]
  apply congrArg (FiniteLaw.real _)
  funext draw
  rw [affineTwoTerminalValue_outer]
  apply congrArg (FiniteLaw.real _)
  funext x
  unfold affineTwoPairTerminal
  congr 1
  apply congrArg (intervalMean 0 _)
  funext t
  exact expandedUpperCopies_reindex List.length_ofFn _ _ _ _ _

/-! ## The single affine stage -/

/-- Paper, `integer-fixed.tex`: the two-readout inner mean is the mean over the
original affine pool (copy of `Local.affine_localInnerMean_eq_pool_atEpsilon`). -/
theorem dilTwoInnerMean_eq_affinePool {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon : ℝ) {N : ℝ} (hN : 1 ≤ N) (c d : ℕ)
    (tableC tableD : OriginalWindowIndex shape → ℕ → ℂ) (datum : LocalDatum shape)
    (shiftC shiftD : LocalLabel shape → ℝ) :
    dilTwoInnerMean fixed epsilon N c d tableC tableD datum shiftC shiftD =
      (upperUniformLaw (affinePoolLengthAtEpsilon fixed epsilon N)
        (affinePoolLengthAtEpsilon_pos fixed epsilon hN)).complex
        (fun z => originalTwoIntegerFunction fixed epsilon N c d tableC tableD datum shiftC shiftD
          ((affineOriginalState datum).eval
            (upperPoolInput (affinePoolLengthAtEpsilon fixed epsilon N) z))) := by
  rw [affinePool_complex_atEpsilon fixed epsilon hN datum, dilTwoInnerMean_eq_original]
  rfl

/-- The fixed coefficient of the affine two-readout upper error. -/
def affineTwoUpperError {shape : LocalShape} (fixed : LocalFixed shape) (epsilon : ℝ) (c a : ℕ) :
    ℝ :=
  2 * (localWindowCapAtEpsilon fixed epsilon : ℝ) * ((2 : ℝ) ^ (a - 1) *
    (320 * (2 * (c : ℝ) + (localBaseCap shape : ℝ)))) + 6 * ((2 : ℝ) ^ a - 1)

theorem affineTwoUpperError_nonneg {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon : ℝ) (c a : ℕ) : 0 ≤ affineTwoUpperError fixed epsilon c a := by
  have hpow : (1 : ℝ) ≤ 2 ^ a := one_le_pow₀ (by norm_num)
  unfold affineTwoUpperError
  have h6 : 0 ≤ 6 * ((2 : ℝ) ^ a - 1) := by linarith
  positivity

/-- Paper, `integer-fixed.tex`: the single affine stage for two readouts, with the
original laws, for any nonempty law list (adapted copy of `Local.affine_upper_step_atEpsilon` and
`Local.affineUpperErrorAtEpsilon_bound`). The error is that of every readout `(j,e)` with
multiplier `e ≤ c`. -/
theorem affine_two_upper_list_atEpsilon {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : shape.degree = 1) {epsilon N : ℝ} (hN : 1 ≤ N)
    (grid : LocalGrid fixed epsilon N) (c d : ℕ) (hd : 1 ≤ d) (hdc : d ≤ c)
    (tableC tableD : OriginalWindowIndex shape → ℕ → ℂ)
    (hbound : ∀ j ∈ originalFullWindows fixed epsilon N, ∀ v,
      v < localBaseRadix fixed epsilon N j.1.2.1 → ‖tableC j v‖ ≤ 1 ∧ ‖tableD j v‖ ≤ 1)
    (hunit : ∀ j ∈ originalUpperWindows grid, ∀ v,
      v < localBaseRadix fixed epsilon N j.1.2.1 → ‖tableC j v‖ = 1 ∧ ‖tableD j v‖ = 1)
    (datum : LocalDatum shape) (shiftC shiftD : LocalLabel shape → ℝ)
    (hroot : LocalRootTests grid datum)
    (hQ : 4 ≤ localRadix fixed epsilon N)
    (hheight : ∀ a, grid.lowerHeight a ≤ localUpperHeight fixed epsilon N a)
    (hsize : ∀ a, 2 * c + shape.base a ≤ localRadix fixed epsilon N)
    (laws : List (FiniteLaw (AffineOriginalDrawSample fixed epsilon N)))
    (hne : laws ≠ []) (htwist : datum.twist.natDegree < laws.length)
    (hmargin : (laws.length + 1) * localRadix fixed epsilon N ^ 200 ≤ localOuterLength N)
    (hinterval : localRadix fixed epsilon N ^ 6 *
      localRadix fixed epsilon N ^ 200 ≤ localOuterLength N)
    (hQa : ∀ a, 4 ≤ localBaseRadix fixed epsilon N a)
    (hcount : (originalUpperWindows grid).card ≤ localWindowCapAtEpsilon fixed epsilon)
    (direction : OriginalWindowIndex shape → Fin laws.length)
    (hlaws : ∀ j (hj : j ∈ originalUpperWindows grid), laws.get (direction j) =
      selectedAffineOriginalLaw grid datum hs hroot hQ j hj) :
    ‖dilTwoInnerMean fixed epsilon N c d tableC tableD datum shiftC shiftD‖ ^ (2 ^ laws.length) ≤
      (drawProductLaw laws).real (fun draw =>
        (upperUniformLaw (affinePoolLengthAtEpsilon fixed epsilon N)
            (affinePoolLengthAtEpsilon_pos fixed epsilon hN)).real
          (affineTwoTerminalValue fixed hN grid c d tableC tableD datum shiftC shiftD draw)) +
      affineTwoUpperError fixed epsilon c laws.length / localRadix fixed epsilon N := by
  let length := affinePoolLengthAtEpsilon fixed epsilon N
  let state := affineOriginalState datum
  let Q := localRadix fixed epsilon N
  let Qa (j : OriginalWindowIndex shape) := localBaseRadix fixed epsilon N j.1.2.1
  let phase (j : OriginalWindowIndex shape) (z : ℤ) :=
    (datum.polynomial j.1).eval (z : ℝ) / (Qa j : ℝ) ^ j.2
  let origin (x : UpperUniformPool length) : ℝ :=
    ((state.fix 1 0).eval (upperPoolInput length x) : ℝ)
  have hassigned := affine_assigned_atEpsilon grid hheight
  have hterminal : remainingUpperWindows (originalFullWindows fixed epsilon N)
      (affineScheduledOwnerAtEpsilon grid) 1 = originalLowerWindows grid :=
    affine_terminal_population_atEpsilon grid hheight
  have hcoef : state.coefficient 1 = 1 := by
    change (affineOriginalState datum).coefficient 1 = 1
    rw [show (1 : Fin 2) = (0 : Fin 1).succ by decide]
    rfl
  have hlen : length 1 = localOuterLength N := by
    change affinePoolLengthAtEpsilon fixed epsilon N 1 = _
    rw [show (1 : Fin 2) = (0 : Fin 1).succ by decide]
    rfl
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have hcQ : (c : ℝ) ≤ (Q : ℝ) ^ 10 := by
    have h1 : c ≤ Q := by have := hsize fixed.reference.2.1; omega
    calc (c : ℝ) ≤ Q := by exact_mod_cast h1
      _ = (Q : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (Q : ℝ) ^ 10 := pow_le_pow_right₀ hQ1 (by norm_num)
  have h := two_population_twist_list length (affinePoolLengthAtEpsilon_pos fixed epsilon hN)
    state 1 affineInitialCopy (originalFullWindows fixed epsilon N)
    (affineScheduledOwnerAtEpsilon grid) 0 Qa (fun j => shape.base j.1.2.1) c d hd hdc
    tableC tableD (fun j => shiftC j.1 / (Qa j : ℝ) ^ j.2) (fun j => shiftD j.1 / (Qa j : ℝ) ^ j.2)
    phase
    (fun j _ => localBaseRadix_pos_for_cells fixed _ N j.1.2.1)
    (by
      intro j hj v hv
      rw [hterminal] at hj
      apply hbound j _ v hv
      rw [original_windows_partition grid hheight]
      exact Finset.mem_union_left _ hj)
    (by
      intro j hj v hv
      rw [hassigned] at hj
      exact hunit j hj v hv) hQ
    (pow_pos (by omega : 0 < Q) 200) (by simpa only [hlen] using hinterval)
    (by decide : 1 ≤ (1 : ℕ))
    laws hne datum.twist htwist (by simpa only [hlen] using hmargin) (fun _ => 1)
    (fun pair x => (datum.polynomial pair.2.1).eval (origin x) / (Qa pair.2 : ℝ) ^ pair.2.2)
    (fun pair _ => datum.leading pair.2.1.1 / (Qa pair.2 : ℝ) ^ pair.2.2)
    (fun _ _ => 0)
    (fun j _ => hQa j.1.2.1)
    (fun j _ => localBaseRadix_le_selected fixed _ _ j.1.2.1)
    (fun j _ => localBaseRadix_original_comparison fixed _ _ j.1.2.1)
    (fun pair _ => by simpa only [mul_one] using hsize pair.2.1.2.1)
    hcQ
    (fun _ _ _ => by simp)
    (by
      intro pair _ x y _
      refine ⟨0, ?_⟩
      simp only [phase, affineInitialCopy, hcoef, one_mul, add_zero,
        Polynomial.eval_zero, Int.cast_zero]
      rw [Int.cast_add]
      exact affine_original_phase_shift datum hs pair.2.1 (origin x) (y : ℝ)
        ((Qa pair.2 : ℝ) ^ pair.2.2))
    (fun _ _ _ _ _ => by simp only [Polynomial.eval_zero, abs_zero]; positivity)
    (fun pair => direction pair.2)
    (by
      intro draw hdraw pair hpair x
      have hj : pair.2 ∈ originalUpperWindows grid := by
        simpa only [hassigned] using (Finset.mem_product.1 hpair).2
      simpa only [Nat.cast_one, mul_one, Qa] using
        selectedAffineOriginalLaw_list_support grid datum hs hroot hQ
          pair.2 hj laws (direction pair.2) (hlaws pair.2 hj) draw hdraw)
  simp only [remainingUpperWindows_zero, upperCopyProduct_affineInitial] at h
  simp only [hterminal, hcoef, hlen, hassigned] at h
  rw [dilTwoInnerMean_eq_affinePool fixed epsilon hN]
  refine (le_of_eq ?_).trans (h.trans ?_)
  · rfl
  rw [add_assoc]
  apply add_le_add le_rfl
  have hQpos : (0 : ℝ) < Q := by linarith
  let C : ℝ := (2 : ℝ) ^ (laws.length - 1) *
    (320 * (2 * (c : ℝ) + (localBaseCap shape : ℝ)) / Q)
  have hC : 0 ≤ C := by positivity
  refine (add_le_add (Finset.sum_le_card_nsmul _ _ C ?_) le_rfl).trans ?_
  · intro pair _
    have hm : (twoReadoutMultiplier c d pair.2.2 : ℝ) ≤ c := by
      exact_mod_cast twoReadoutMultiplier_le hdc pair.2.2
    have hb : (shape.base pair.2.1.1.2.1 : ℝ) ≤ localBaseCap shape := by
      exact_mod_cast localBaseCap_ge shape pair.2.1.1.2.1
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply div_le_div_of_nonneg_right _ hQpos.le
    push_cast
    nlinarith
  have hcard : ((Finset.univ : Finset PUnit.{1}).product
      (originalUpperWindows grid ×ˢ (Finset.univ : Finset (Fin 2)))).card ≤
      2 * localWindowCapAtEpsilon fixed epsilon := by
    rw [Finset.product_eq_sprod, Finset.card_product, Finset.card_product]
    simp only [Finset.card_univ, Fintype.card_punit, Fintype.card_fin, one_mul]
    omega
  have hratio : Q ^ 200 * Q ≤ localOuterLength N := by
    calc
      _ = Q * Q ^ 200 := Nat.mul_comm _ _
      _ ≤ Q ^ 6 * Q ^ 200 := Nat.mul_le_mul_right _ (by
        simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < Q) (by omega : 1 ≤ 6))
      _ ≤ _ := hinterval
  have hvd := vdError_le_inverse_radix (by omega : 0 < Q)
    (affinePoolLengthAtEpsilon_pos fixed epsilon hN 1) hratio (a := laws.length)
  rw [nsmul_eq_mul]
  have hcardR : (((Finset.univ : Finset PUnit.{1}).product
      (originalUpperWindows grid ×ˢ (Finset.univ : Finset (Fin 2)))).card : ℝ) ≤
      2 * (localWindowCapAtEpsilon fixed epsilon : ℝ) := by exact_mod_cast hcard
  calc
    _ ≤ 2 * (localWindowCapAtEpsilon fixed epsilon : ℝ) * C +
        6 * ((2 : ℝ) ^ laws.length - 1) / Q :=
      add_le_add (mul_le_mul_of_nonneg_right hcardR hC) hvd
    _ = _ := by unfold affineTwoUpperError; dsimp only [C, Q]; ring

/-- Paper, `integer-fixed.tex`: the single affine stage for two readouts under the
original independent pair law (adapted copy of `Local.affine_upper_family_atEpsilon`). -/
theorem affine_two_upper_family_atEpsilon {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : shape.degree = 1) {epsilon N : ℝ} (hN : 1 ≤ N)
    (grid : LocalGrid fixed epsilon N) (c d : ℕ) (hd : 1 ≤ d) (hdc : d ≤ c)
    (tableC tableD : OriginalWindowIndex shape → ℕ → ℂ)
    (hbound : ∀ j ∈ originalFullWindows fixed epsilon N, ∀ v,
      v < localBaseRadix fixed epsilon N j.1.2.1 → ‖tableC j v‖ ≤ 1 ∧ ‖tableD j v‖ ≤ 1)
    (hunit : ∀ j ∈ originalUpperWindows grid, ∀ v,
      v < localBaseRadix fixed epsilon N j.1.2.1 → ‖tableC j v‖ = 1 ∧ ‖tableD j v‖ = 1)
    (datum : LocalDatum shape) (shiftC shiftD : LocalLabel shape → ℝ)
    (hroot : LocalRootTests grid datum)
    (hQ : 4 ≤ localRadix fixed epsilon N)
    (hheight : ∀ b, grid.lowerHeight b ≤ localUpperHeight fixed epsilon N b)
    (hsize : ∀ b, 2 * c + shape.base b ≤ localRadix fixed epsilon N)
    (hQa : ∀ b, 4 ≤ localBaseRadix fixed epsilon N b)
    {a : ℕ} (ha : 0 < a) (htwist : shape.twistDegree < a)
    (hcard : (originalUpperWindows grid).card ≤ a)
    (hcount : (originalUpperWindows grid).card ≤ localWindowCapAtEpsilon fixed epsilon)
    (hmargin : (a + 1) * localRadix fixed epsilon N ^ 200 ≤ localOuterLength N)
    (hinterval : localRadix fixed epsilon N ^ 6 *
      localRadix fixed epsilon N ^ 200 ≤ localOuterLength N)
    (fallback : OriginalWindowIndex shape) (hfallback : fallback ∈ originalUpperWindows grid) :
    let family := affineOriginalFamily grid datum hs hroot hQ a fallback hfallback
    letI : Nonempty (Fin (localOuterLength N)) :=
      ⟨⟨0, affinePoolLengthAtEpsilon_pos fixed epsilon hN 1⟩⟩
    ‖dilTwoInnerMean fixed epsilon N c d tableC tableD datum shiftC shiftD‖ ^ (2 ^ a) ≤
      (FiniteLaw.independent (fun i => (family i).prod (family i))).real (fun pairs =>
        (FiniteLaw.uniform (Fin (localOuterLength N))).real
          (fun x => affineTwoPairTerminal fixed grid c d tableC tableD datum shiftC shiftD pairs
            (x.val : ℤ))) +
      affineTwoUpperError fixed epsilon c a / localRadix fixed epsilon N := by
  dsimp only
  let family := affineOriginalFamily grid datum hs hroot hQ a fallback hfallback
  let laws := List.ofFn family
  have hlen : laws.length = a := List.length_ofFn
  have hne : laws ≠ [] := by
    intro hh
    have := congrArg List.length hh
    simp only [hlen, List.length_nil] at this
    omega
  let direction (j : OriginalWindowIndex shape) : Fin laws.length :=
    Fin.cast hlen.symm (allocatedUpperDirection (originalUpperWindows grid) ha hcard j)
  have hlaws (j : OriginalWindowIndex shape) (hj : j ∈ originalUpperWindows grid) :
      laws.get (direction j) = selectedAffineOriginalLaw grid datum hs hroot hQ j hj := by
    have heq : laws.get (direction j) =
        family (allocatedUpperDirection (originalUpperWindows grid) ha hcard j) := by
      simp only [laws, direction, List.get_ofFn]
      congr 1
    rw [heq]
    exact affineOriginalFamily_assigned grid datum hs hroot hQ ha hcard fallback hfallback j hj
  have h := affine_two_upper_list_atEpsilon fixed hs hN grid c d hd hdc tableC tableD hbound hunit
    datum shiftC shiftD hroot hQ hheight hsize laws hne
    (by simpa only [hlen] using datum.twistDegree_le.trans_lt htwist)
    (by simpa only [hlen] using hmargin) hinterval hQa hcount direction hlaws
  have hd' := affineTwoTerminalValue_ofFn fixed hN grid c d tableC tableD datum shiftC shiftD family
  change (drawProductLaw laws).real _ = _ at hd'
  rw [hd'] at h
  simpa only [hlen] using h

/-- Paper, `integer-fixed.tex`: the affine two-readout upper estimate at a fixed smaller
epsilon; all budgets are paid before the tables and the data (adapted copy of
`Local.eventually_affine_upper_atEpsilon`). -/
theorem eventually_affine_two_upper_atEpsilon {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : shape.degree = 1) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hsmaller : epsilon ≤ localEpsilon fixed) (c d : ℕ) (hd : 1 ≤ d) (hdc : d ≤ c) :
    ∀ᶠ N : ℝ in atTop, ∀ (hN : 1 ≤ N)
      (grid : LocalGrid fixed epsilon N) (tableC tableD : OriginalWindowIndex shape → ℕ → ℂ),
      (∀ j ∈ originalFullWindows fixed epsilon N, ∀ v,
        v < localBaseRadix fixed epsilon N j.1.2.1 → ‖tableC j v‖ ≤ 1 ∧ ‖tableD j v‖ ≤ 1) →
      (∀ j ∈ originalUpperWindows grid, ∀ v,
        v < localBaseRadix fixed epsilon N j.1.2.1 → ‖tableC j v‖ = 1 ∧ ‖tableD j v‖ = 1) →
      ∀ (datum : LocalDatum shape) (shiftC shiftD : LocalLabel shape → ℝ)
      (hroot : LocalRootTests grid datum)
      (hQ : 4 ≤ localRadix fixed epsilon N)
      (hfallback : originalUpperFallback grid ∈ originalUpperWindows grid),
    let a := affineDirectionsAtEpsilon fixed epsilon
    let family := affineOriginalFamily grid datum hs hroot hQ a (originalUpperFallback grid)
      hfallback
    letI : Nonempty (Fin (localOuterLength N)) :=
      ⟨⟨0, affinePoolLengthAtEpsilon_pos fixed epsilon hN 1⟩⟩
    ‖dilTwoInnerMean fixed epsilon N c d tableC tableD datum shiftC shiftD‖ ^ (2 ^ a) ≤
      (FiniteLaw.independent (fun i => (family i).prod (family i))).real (fun pairs =>
        (FiniteLaw.uniform (Fin (localOuterLength N))).real
          (fun x => affineTwoPairTerminal fixed grid c d tableC tableD datum shiftC shiftD pairs
            (x.val : ℤ))) +
      affineTwoUpperError fixed epsilon c a / localRadix fixed epsilon N := by
  filter_upwards [eventually_original_grid_sizes_atEpsilon fixed hepsilon,
    eventually_local_height_cap_atEpsilon fixed hepsilon,
    eventually_original_lower_lt_upper_atEpsilon fixed hepsilon hsmaller,
    eventually_affine_cube_budget_atEpsilon fixed hs hepsilon hsmaller
      (affineDirectionsAtEpsilon fixed epsilon),
    eventually_localRadix_ge_atEpsilon fixed hepsilon (2 * c + localBaseCap shape)]
    with N hgrid hheight hstrict hbudget hlarge
  intro hN grid tableC tableD hbound hunit datum shiftC shiftD hroot hQ hfallback
  have hcount := originalUpperWindows_card_le_atEpsilon grid (fun b => (hheight grid b).2)
  have htwist := (affineDirectionsAtEpsilon_bounds fixed epsilon).2
  have hcap := (affineDirectionsAtEpsilon_bounds fixed epsilon).1
  have hsize (b : Fin shape.baseCount) : 2 * c + shape.base b ≤ localRadix fixed epsilon N :=
    (Nat.add_le_add_left (localBaseCap_ge shape b) _).trans hlarge
  exact affine_two_upper_family_atEpsilon fixed hs hN grid c d hd hdc tableC tableD hbound hunit
    datum shiftC shiftD hroot hQ (fun b => (hstrict grid b).le) hsize (fun b => (hgrid b).1)
    (a := affineDirectionsAtEpsilon fixed epsilon) (by omega) htwist (hcount.trans hcap) hcount
    (hbudget _ le_rfl).1 (hbudget _ le_rfl).2 (originalUpperFallback grid) hfallback

/-- Paper, `integer-fixed.tex`: the affine two-readout upper moment under the original
data measure and pair kernel (adapted copy of `Local.eventually_affine_moment_atEpsilon`). -/
theorem eventually_affine_two_moment_atEpsilon {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : shape.degree = 1) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hsmaller : epsilon ≤ localEpsilon fixed) (c d : ℕ) (hd : 1 ≤ d) (hdc : d ≤ c) :
    ∀ᶠ N : ℝ in atTop, ∀ (_ : 1 ≤ N)
      (grid : LocalGrid fixed epsilon N) (tableC tableD : OriginalWindowIndex shape → ℕ → ℂ),
      (∀ j ∈ originalFullWindows fixed epsilon N, ∀ v,
        v < localBaseRadix fixed epsilon N j.1.2.1 → ‖tableC j v‖ ≤ 1 ∧ ‖tableD j v‖ ≤ 1) →
      (∀ j ∈ originalUpperWindows grid, ∀ v,
        v < localBaseRadix fixed epsilon N j.1.2.1 → ‖tableC j v‖ = 1 ∧ ‖tableD j v‖ = 1) →
      ∀ (count : ℕ) (data : LocalData shape count)
      (shiftC shiftD : Fin count → LocalLabel shape → ℝ)
      (hroot : ∀ i, 0 < data.mass i → LocalRootTests grid (data.datum i))
      (_ : (∑ i, data.mass i) ≤ fixed.massBound)
      (hQ : 4 ≤ localRadix fixed epsilon N)
      (hfallback : originalUpperFallback grid ∈ originalUpperWindows grid),
    let a := affineDirectionsAtEpsilon fixed epsilon
    let kernel := affineOriginalPairKernel grid data hs hroot hQ a (originalUpperFallback grid)
      hfallback
    (∫ p, ‖dilTwoInnerMean fixed epsilon N c d tableC tableD (data.datum p.1) (shiftC p.1)
        (shiftD p.1)‖ ^ (2 ^ a) ∂affineExtendedMeasure data kernel) ≤
      (∫ p, affineTwoPairTerminal fixed grid c d tableC tableD (data.datum p.1) (shiftC p.1)
          (shiftD p.1) p.2.2 (p.2.1.val : ℤ) ∂affineExtendedMeasure data kernel) +
      fixed.massBound * affineTwoUpperError fixed epsilon c a / localRadix fixed epsilon N := by
  filter_upwards [eventually_affine_two_upper_atEpsilon fixed hs hepsilon hsmaller c d hd hdc]
    with N hupper
  intro hN grid tableC tableD hbound hunit count data shiftC shiftD hroot hmass hQ hfallback
  dsimp only
  let a := affineDirectionsAtEpsilon fixed epsilon
  let kernel := affineOriginalPairKernel grid data hs hroot hQ a (originalUpperFallback grid)
    hfallback
  have hZ : 0 < localOuterLength N := affinePoolLengthAtEpsilon_pos fixed epsilon hN 1
  apply affine_extended_moment_integration data kernel hZ
    (fun i => ‖dilTwoInnerMean fixed epsilon N c d tableC tableD (data.datum i) (shiftC i)
      (shiftD i)‖)
    (fun i x pairs => affineTwoPairTerminal fixed grid c d tableC tableD (data.datum i)
      (shiftC i) (shiftD i) pairs (x.val : ℤ))
    (2 ^ a) (by exact_mod_cast (show 0 < localRadix fixed epsilon N by omega))
    (affineTwoUpperError_nonneg fixed epsilon c a) hmass
  intro i hi
  have h := hupper hN grid tableC tableD hbound hunit (data.datum i) (shiftC i) (shiftD i)
    (hroot i hi) hQ hfallback
  dsimp only at h
  let _ : Nonempty (Fin (localOuterLength N)) := ⟨⟨0, hZ⟩⟩
  rw [FiniteLaw.real_commute] at h
  rw [FiniteLaw.uniform_real] at h
  simp only [Fintype.card_fin] at h
  convert h using 1
  congr 2
  rw [div_eq_mul_inv, mul_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  dsimp only [kernel, affineOriginalPairKernel]
  rw [affineOriginalDataFamily_positive grid data hs hroot hQ a (originalUpperFallback grid)
    hfallback i hi]

/-- The two-readout quantity is at most the integral of the inner means under the original
affine extended measure (adapted copy of `Local.affine_target_initial_integral_atEpsilon`). -/
theorem affine_two_target_initial_integral {shape : LocalShape}
    (fixed : LocalFixed shape) (epsilon : ℝ) {N : ℝ} (c d : ℕ)
    (tableC tableD : OriginalWindowIndex shape → ℕ → ℂ) {count : ℕ} (data : LocalData shape count)
    (shiftC shiftD : Fin count → LocalLabel shape → ℝ)
    {δ : Type*} [Fintype δ] [MeasurableSpace δ] [MeasurableSingletonClass δ]
    (kernel : Fin count → Fin (localOuterLength N) → FiniteLaw δ)
    (hZ : 0 < localOuterLength N) (amplitude : Fin count → ℂ)
    (hamp : ∀ i, ‖amplitude i‖ ≤ 1) :
    dilTwoContractionQuantity fixed epsilon N c d tableC tableD data shiftC shiftD amplitude ≤
      ∫ p, ‖dilTwoInnerMean fixed epsilon N c d tableC tableD (data.datum p.1) (shiftC p.1)
        (shiftD p.1)‖ ∂affineExtendedMeasure data kernel := by
  rw [affineExtendedMeasure_data_integral data kernel hZ
    (fun i => ‖dilTwoInnerMean fixed epsilon N c d tableC tableD (data.datum i) (shiftC i)
      (shiftD i)‖)]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (data.mass_nonneg i)
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (hamp i) (norm_nonneg _)).trans_eq (one_mul _)

end GelfondSarnak.AutomaticOrbits
