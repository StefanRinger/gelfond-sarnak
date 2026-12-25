import GelfondSarnak.AutomaticOrbits.TwoReadoutUpper
import GelfondSarnak.Local.UpperCellIteration

/-!
# Two-readout values on the unchanged upper iteration model

Paper, `integer-fixed.tex`: "We use one model `U` common to the two dilations": the upper
elimination runs on the geometry of the model: the same intervals, prefixes, laws, copies,
kernel and directions (`Local.UpperIterationModel`). Only the window values are replaced by the
products of the two readouts (`twoModelWindow`, `twoModelValue`; compare the cell values
`Local.UpperIterationModel.cellWindow`, `cellValue`, of which the definitions and proofs below
are adapted copies with two readouts).

* `TwoStageRegular`: the regularity of the model stage (`Local.UpperIterationModel.StageRegular`)
  together with the two-readout requirements: the monomial bound `2cm + base ≤ Q`, `c ≤ Q^{10}`
  and the model perturbation at most `Q^{-20}` (`integer-fixed.tex`).
* `two_stage_elimination`: one stage, with the error `twoStageError`;
  `twoStageError_le`: at most `2c` times the model error coefficient over `Q`.
* `original_causal_upper_two_iteration`: the complete causal iteration
  (`Local.causal_elimination_inverse_radix`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.AutomaticOrbits
open Local Probability

universe v

variable {κ : Type v} (model : UpperIterationModel κ)

/-- The two readouts of one model window (compare `Local.UpperIterationModel.cellWindow`). -/
def twoModelWindow (c d : ℕ) (tableC tableD : κ → ℕ → ℂ) (shiftC shiftD : κ → ℝ)
    (j : κ) (z : ℤ) : ℂ :=
  twoReadoutWindow model.windowRadix c d tableC tableD shiftC shiftD
    (fun j z => (model.polynomial j).eval (z : ℝ) / model.modulus j) j z

/-- The future mean of the model with the window values replaced by two-readout values
(compare `Local.UpperIterationModel.cellValue`). -/
def twoModelValue (c d : ℕ) (tableC tableD : κ → ℕ → ℂ) (shiftC shiftD : κ → ℝ) (n : ℕ)
    (h : History model.DrawPool n × History model.UniformPool n) : ℝ :=
  ‖(upperUniformLaw model.length model.length_pos).complex (fun x =>
    e ((model.stageTwist n).eval ((model.state n h.2).eval (upperPoolInput model.length x) : ℝ)) *
      upperCopyProduct (model.copies n h.1)
        (fun z => ∏ j ∈ remainingUpperWindows model.windows model.owner n,
          twoModelWindow model c d tableC tableD shiftC shiftD j z)
        ((model.state n h.2).eval (upperPoolInput model.length x)))‖

/-- The two-readout values lie in the unit interval (copy of
`Local.UpperIterationModel.cellValue_bounds`). -/
theorem twoModelValue_bounds (c d : ℕ) (tableC tableD : κ → ℕ → ℂ) (shiftC shiftD : κ → ℝ)
    (hQ : ∀ j ∈ model.windows, 0 < model.windowRadix j)
    (hbound : ∀ j ∈ model.windows, ∀ v, v < model.windowRadix j →
      ‖tableC j v‖ ≤ 1 ∧ ‖tableD j v‖ ≤ 1)
    (n : ℕ) (h : History model.DrawPool n × History model.UniformPool n) :
    0 ≤ twoModelValue model c d tableC tableD shiftC shiftD n h ∧
      twoModelValue model c d tableC tableD shiftC shiftD n h ≤ 1 := by
  refine ⟨norm_nonneg _, ?_⟩
  apply FiniteLaw.norm_complex_le_const
  intro x
  rw [norm_mul, norm_e, one_mul]
  apply norm_upperCopyProduct_le_one
  intro z
  rw [norm_prod]
  apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro j hj
  have hj' : j ∈ model.windows := (Finset.mem_filter.1 hj).1
  exact norm_twoReadoutWindow_le_one _ c d tableC tableD shiftC shiftD _ j (hQ j hj')
    (hbound j hj') z

/-- The initial two-readout value is the twisted full two-readout product (copy of
`Local.UpperIterationModel.cellValue_initial`). -/
theorem twoModelValue_initial (c d : ℕ) (tableC tableD : κ → ℕ → ℂ) (shiftC shiftD : κ → ℝ) :
    twoModelValue model c d tableC tableD shiftC shiftD 0 (PUnit.unit, PUnit.unit) =
      ‖(upperUniformLaw model.length model.length_pos).complex (fun x =>
        e (model.twist.eval (model.original.eval (upperPoolInput model.length x) : ℝ)) *
          ∏ j ∈ model.windows,
            twoModelWindow model c d tableC tableD shiftC shiftD j
              (model.original.eval (upperPoolInput model.length x)))‖ := by
  unfold twoModelValue
  simp only [UpperIterationModel.stageTwist, if_pos rfl, ite_true, UpperIterationModel.state,
    upperHistoryState, UpperIterationModel.copies, remainingUpperWindows_zero,
    upperHistoryCopies_initial]

/-- The terminal two-readout value retains exactly the lower population (copy of
`Local.UpperIterationModel.cellValue_terminal`). -/
theorem twoModelValue_terminal (c d : ℕ) (tableC tableD : κ → ℕ → ℂ) (shiftC shiftD : κ → ℝ)
    (hpos : 0 < model.stages) (lower : Finset κ)
    (hlower : remainingUpperWindows model.windows model.owner model.stages = lower)
    (h : History model.DrawPool model.stages × History model.UniformPool model.stages) :
    twoModelValue model c d tableC tableD shiftC shiftD model.stages h =
      ‖(upperUniformLaw model.length model.length_pos).complex (fun x =>
        upperCopyProduct (model.copies model.stages h.1)
          (fun z => ∏ j ∈ lower, twoModelWindow model c d tableC tableD shiftC shiftD j z)
          ((model.state model.stages h.2).eval (upperPoolInput model.length x)))‖ := by
  simp only [twoModelValue, UpperIterationModel.stageTwist, if_neg (Nat.ne_of_gt hpos),
    Polynomial.eval_zero, e_zero, one_mul, hlower]

/-- The regularity of one stage for two readouts: the model regularity, the two-readout monomial
bound `2cm + base ≤ Q`, `c ≤ Q^{10}` and the model perturbation at most `Q^{-20}`
(`integer-fixed.tex`). -/
structure TwoStageRegular (c : ℕ) (n : ℕ) (d : History model.DrawPool n)
    (u : History model.UniformPool n) : Prop where
  regular : model.StageRegular n d u
  size : ∀ pair ∈ model.assigned n,
    2 * (c * (upperPrefixSlope (model.state n u) (model.current n) (model.copies n d pair.1)
      (model.polynomial pair.2) (model.modulus pair.2)).support.card) +
        model.comparisonBase pair.2 ≤ model.radix
  multiplier : (c : ℝ) ≤ (model.radix : ℝ) ^ 10
  affine : ∀ pair ∈ model.assigned n, ∀ x : model.UniformPool,
    UpperPolynomialAffineAt20 (model.polynomial pair.2) (model.modulus pair.2)
      (((model.state n u).fix (model.current n) 0).eval (upperPoolInput model.length x) +
        (model.copies n d pair.1).offset)
      ((model.state n u).coefficient (model.current n)) model.degree
      (model.length (model.current n)) model.radix

/-- The exact two-readout stage error: the pair error of every readout `(j,e)` of every assigned
copy, with the monomial count `e·m`, and the van der Corput error. -/
def twoStageError (c d : ℕ) (n : ℕ) (dh : History model.DrawPool n)
    (u : History model.UniformPool n) : ℝ :=
  (∑ pair ∈ (Finset.univ : Finset (UpperCopyIndex model.directions n)).product
      (assignedUpperWindows model.windows model.owner n ×ˢ (Finset.univ : Finset (Fin 2))),
    (2 : ℝ) ^ (model.directions n - 1) *
      (160 * ((model.degree : ℝ) + 1) *
        (2 * (twoReadoutMultiplier c d pair.2.2 *
          (upperPrefixSlope (model.state n u) (model.current n) (model.copies n dh pair.1)
            (model.polynomial pair.2.1) (model.modulus pair.2.1)).support.card) +
          model.comparisonBase pair.2.1) / model.radix)) +
    vdError (model.directions n) (model.drawLength n) (model.length (model.current n))

/-- Paper, `integer-fixed.tex`: the two-readout population obeys the original causal
stage estimate with the same kernel, future uniforms and copies (adapted copy of
`Local.UpperIterationModel.cell_stage_elimination`). -/
theorem two_stage_elimination (c d : ℕ) (hd : 1 ≤ d) (hdc : d ≤ c)
    (tableC tableD : κ → ℕ → ℂ) (shiftC shiftD : κ → ℝ)
    (n : ℕ) (hn : n < model.stages)
    (dh : History model.DrawPool n) (u : History model.UniformPool n)
    (regular : TwoStageRegular model c n dh u)
    (hQretained : ∀ j ∈ remainingUpperWindows model.windows model.owner (n + 1),
      0 < model.windowRadix j)
    (hbound : ∀ j ∈ remainingUpperWindows model.windows model.owner (n + 1),
      ∀ v, v < model.windowRadix j → ‖tableC j v‖ ≤ 1 ∧ ‖tableD j v‖ ≤ 1)
    (hunit : ∀ j ∈ assignedUpperWindows model.windows model.owner n,
      ∀ v, v < model.windowRadix j → ‖tableC j v‖ = 1 ∧ ‖tableD j v‖ = 1) :
    twoModelValue model c d tableC tableD shiftC shiftD n (dh, u) ^ (2 ^ model.directions n) ≤
      (model.kernel n dh u).real (fun draw => (model.uniforms n).real (fun y =>
        twoModelValue model c d tableC tableD shiftC shiftD (n + 1) ((dh, draw), (u, y)))) +
        twoStageError model c d n dh u := by
  let family := model.family n dh u
  let copies := model.copies n dh
  let state := model.state n u
  let V (z : ℤ) := ∏ j ∈ remainingUpperWindows model.windows model.owner (n + 1),
    twoModelWindow model c d tableC tableD shiftC shiftD j z
  have hcoefficient := model.state_current_coefficient n u regular.regular.fresh
  have h := two_population_selected_twist model.length model.length_pos state (model.current n)
    copies model.windows model.owner n model.windowRadix model.comparisonBase c d hd hdc
    tableC tableD shiftC shiftD hQretained hbound hunit
    model.polynomial model.polynomial_degree model.modulus model.radix_ge (model.drawLength_pos n)
    regular.regular.interval model.degree_pos (model.stageTwist n) (model.stageTwist_degree n)
    (model.directions_pos n) regular.regular.cardinality regular.regular.margin
    (model.futureRadius n) (model.futureRadius_ge n) regular.regular.future
    regular.regular.radix_ge regular.regular.radix_le regular.regular.comparison regular.size
    regular.multiplier regular.affine
  dsimp only at h
  have hlen : (List.ofFn family).length = model.directions n := List.length_ofFn
  let f (pairs : Fin (model.directions n) → Fin (model.drawLength n) × Fin (model.drawLength n)) : ℝ :=
    (upperUniformLaw model.length model.length_pos).real (fun y =>
      ‖(upperUniformLaw model.length model.length_pos).complex (fun x =>
        upperCopyProduct (expandedUpperCopies copies (model.step n) (fun i => drawDifference (pairs i))) V
          ((state.fix (model.current n) ((y (model.current n)).val : ℤ)).eval
            (upperPoolInput model.length x)))‖)
  have hdist :
      (drawProductLaw (List.ofFn family)).real (fun draw =>
        (upperUniformLaw model.length model.length_pos).real (fun y =>
          ‖(upperUniformLaw model.length model.length_pos).complex (fun x =>
            upperCopyProduct (expandedUpperCopies copies (state.coefficient (model.current n))
              (drawVector draw)) V
              ((state.fix (model.current n) ((y (model.current n)).val : ℤ)).eval
                (upperPoolInput model.length x)))‖)) =
        (FiniteLaw.independent (fun i => (family i).prod (family i))).real f := by
    have href := drawProductLaw_ofFn_real family f
    rw [← href]
    apply congrArg (FiniteLaw.real _)
    funext draw
    apply congrArg (FiniteLaw.real _)
    funext y
    congr 1
    apply congrArg (FiniteLaw.complex _)
    funext x
    rw [expandedUpperCopies_reindex hlen, drawVector_eq_pairVector]
    change upperCopyProduct (expandedUpperCopies copies (state.coefficient (model.current n)) _) V _ = _
    rw [hcoefficient]
  have hkernel : (model.kernel n dh u).real (fun draw => (model.uniforms n).real (fun y =>
        twoModelValue model c d tableC tableD shiftC shiftD (n + 1) ((dh, draw), (u, y)))) =
      (FiniteLaw.independent (fun i => (family i).prod (family i))).real f := by
    rw [UpperIterationModel.kernel, dif_pos hn, upperStagePoolLaw_real]
    apply congrArg (FiniteLaw.real _)
    funext pairs
    apply congrArg (FiniteLaw.real _)
    funext y
    simp only [twoModelValue, UpperIterationModel.stageTwist, if_neg (by omega : n + 1 ≠ 0),
      Polynomial.eval_zero, e_zero, one_mul]
    apply congrArg (fun z : ℂ => ‖z‖)
    apply congrArg (FiniteLaw.complex _)
    funext x
    simp only [copies, UpperIterationModel.copies, upperHistoryCopies, state,
      UpperIterationModel.state, upperHistoryState, UpperIterationModel.readDraw,
      upperDrawPoolVector_current]
    rfl
  rw [hkernel]
  dsimp only [family, UpperIterationModel.family, copies, state, UpperIterationModel.assigned, V,
    twoModelWindow] at hdist h
  with_unfolding_all rw [hdist] at h
  simpa only [List.length_ofFn, twoStageError, family, UpperIterationModel.family, copies, state,
    UpperIterationModel.assigned, V, twoModelWindow, twoModelValue, add_assoc] using h

/-- The two-readout stage error is at most `2c` times the model error coefficient over the radix
(compare `Local.UpperIterationModel.stageError_le`). -/
theorem twoStageError_le (c d : ℕ) (hd : 1 ≤ d) (hdc : d ≤ c) (n : ℕ)
    (dh : History model.DrawPool n) (u : History model.UniformPool n)
    (hinterval : model.radix ^ 6 * model.drawLength n ≤ model.length (model.current n)) :
    twoStageError model c d n dh u ≤ 2 * c * model.errorConstant n / model.radix := by
  have hQ : 0 < model.radix := by have := model.radix_ge; omega
  have hQr : (0 : ℝ) < model.radix := by exact_mod_cast hQ
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
  have hpow : model.radix ≤ model.radix ^ 6 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hQ (by omega : 1 ≤ 6)
  have hratio : model.drawLength n * model.radix ≤ model.length (model.current n) := by
    calc
      _ = model.radix * model.drawLength n := Nat.mul_comm _ _
      _ ≤ model.radix ^ 6 * model.drawLength n := Nat.mul_le_mul_right _ hpow
      _ ≤ _ := hinterval
  have hvd := vdError_le_inverse_radix hQ (model.length_pos (model.current n)) hratio
    (a := model.directions n)
  let C : ℝ := (2 : ℝ) ^ (model.directions n - 1) *
    (160 * ((model.degree : ℝ) + 1) * (2 * model.monomialCap + model.comparisonCap) / model.radix)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hterm (pair : UpperCopyIndex model.directions n × (κ × Fin 2))
      (hp : pair ∈ (Finset.univ : Finset (UpperCopyIndex model.directions n)).product
        (assignedUpperWindows model.windows model.owner n ×ˢ (Finset.univ : Finset (Fin 2)))) :
      (2 : ℝ) ^ (model.directions n - 1) *
        (160 * ((model.degree : ℝ) + 1) *
          (2 * (twoReadoutMultiplier c d pair.2.2 *
            (upperPrefixSlope (model.state n u) (model.current n) (model.copies n dh pair.1)
              (model.polynomial pair.2.1) (model.modulus pair.2.1)).support.card) +
            model.comparisonBase pair.2.1) / model.radix) ≤ c * C := by
    have hmono := support_card_le_degree_power model.degree_pos
      (upperPrefixSlope (model.state n u) (model.current n) (model.copies n dh pair.1)
        (model.polynomial pair.2.1) (model.modulus pair.2.1))
      (upperPrefixSlope_degree (model.state n u) (model.current n) (model.copies n dh pair.1)
        (model.polynomial pair.2.1) (model.polynomial_degree pair.2.1) (model.modulus pair.2.1))
    have hpw : pair.2.1 ∈ model.windows :=
      (Finset.mem_filter.1 (Finset.mem_product.1 (Finset.mem_product.1 hp).2).1).1
    have hb : model.comparisonBase pair.2.1 ≤ model.comparisonCap := Finset.le_sup hpw
    have hmult := twoReadoutMultiplier_le hdc pair.2.2
    have hnat : 2 * (twoReadoutMultiplier c d pair.2.2 *
        (upperPrefixSlope (model.state n u) (model.current n) (model.copies n dh pair.1)
          (model.polynomial pair.2.1) (model.modulus pair.2.1)).support.card) +
        model.comparisonBase pair.2.1 ≤ c * (2 * model.monomialCap + model.comparisonCap) := by
      have h1 : twoReadoutMultiplier c d pair.2.2 *
          (upperPrefixSlope (model.state n u) (model.current n) (model.copies n dh pair.1)
            (model.polynomial pair.2.1) (model.modulus pair.2.1)).support.card ≤
          c * model.monomialCap := Nat.mul_le_mul hmult hmono
      have h2 : model.comparisonBase pair.2.1 ≤ c * model.comparisonCap :=
        hb.trans (Nat.le_mul_of_pos_left _ (by omega))
      nlinarith
    have hreal : ((2 * (twoReadoutMultiplier c d pair.2.2 *
        (upperPrefixSlope (model.state n u) (model.current n) (model.copies n dh pair.1)
          (model.polynomial pair.2.1) (model.modulus pair.2.1)).support.card) +
        model.comparisonBase pair.2.1 : ℕ) : ℝ) ≤
        (c : ℝ) * (2 * model.monomialCap + model.comparisonCap) := by
      exact_mod_cast hnat
    push_cast at hreal
    dsimp only [C]
    calc _ ≤ (2 : ℝ) ^ (model.directions n - 1) *
          (160 * ((model.degree : ℝ) + 1) *
            ((c : ℝ) * (2 * model.monomialCap + model.comparisonCap)) / model.radix) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply div_le_div_of_nonneg_right _ hQr.le
          exact mul_le_mul_of_nonneg_left hreal (by positivity)
      _ = _ := by ring
  have hsum := Finset.sum_le_sum hterm
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard : ((Finset.univ : Finset (UpperCopyIndex model.directions n)).product
      (assignedUpperWindows model.windows model.owner n ×ˢ (Finset.univ : Finset (Fin 2)))).card ≤
      2 * (Fintype.card (UpperCopyIndex model.directions n) * model.windows.card) := by
    simp only [Finset.product_eq_sprod, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have := Finset.card_filter_le model.windows (fun j => model.owner j = n)
    change _ * ((Finset.filter (fun j => model.owner j = n) model.windows).card * 2) ≤ _
    nlinarith
  have hcount : (((Finset.univ : Finset (UpperCopyIndex model.directions n)).product
      (assignedUpperWindows model.windows model.owner n ×ˢ
        (Finset.univ : Finset (Fin 2)))).card : ℝ) * (c * C) ≤
      (2 * ((Fintype.card (UpperCopyIndex model.directions n) * model.windows.card : ℕ) : ℝ)) *
        (c * C) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast hcard
  have hvd' : vdError (model.directions n) (model.drawLength n) (model.length (model.current n)) ≤
      2 * c * (6 * ((2 : ℝ) ^ model.directions n - 1) / model.radix) := by
    have hnn : 0 ≤ 6 * ((2 : ℝ) ^ model.directions n - 1) / model.radix := by
      have : (1 : ℝ) ≤ 2 ^ model.directions n := one_le_pow₀ (by norm_num)
      positivity
    have h2c : (1 : ℝ) ≤ 2 * c := by linarith
    calc _ ≤ 6 * ((2 : ℝ) ^ model.directions n - 1) / model.radix := hvd
      _ = 1 * (6 * ((2 : ℝ) ^ model.directions n - 1) / model.radix) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h2c hnn
  calc
    twoStageError model c d n dh u ≤
        (2 * ((Fintype.card (UpperCopyIndex model.directions n) * model.windows.card : ℕ) : ℝ)) *
          (c * C) + 2 * c * (6 * ((2 : ℝ) ^ model.directions n - 1) / model.radix) :=
      add_le_add (hsum.trans hcount) hvd'
    _ = _ := by unfold UpperIterationModel.errorConstant; dsimp only [C]; ring

/-- Paper, `integer-fixed.tex`: the complete causal iteration of the model advances the
two-readout values by the finite Jensen iteration, with stage errors `2c` times the model
coefficients (adapted copy of `Local.UpperIterationModel.original_causal_upper_cell_iteration`). -/
theorem original_causal_upper_two_iteration (c d : ℕ) (hd : 1 ≤ d) (hdc : d ≤ c)
    (tableC tableD : κ → ℕ → ℂ) (shiftC shiftD : κ → ℝ)
    (hQ : ∀ j ∈ model.windows, 0 < model.windowRadix j)
    (hbound : ∀ j ∈ model.windows, ∀ v, v < model.windowRadix j →
      ‖tableC j v‖ ≤ 1 ∧ ‖tableD j v‖ ≤ 1)
    (hunit : ∀ n, n < model.stages →
      ∀ j ∈ assignedUpperWindows model.windows model.owner n,
        ∀ v, v < model.windowRadix j → ‖tableC j v‖ = 1 ∧ ‖tableD j v‖ = 1)
    (hregular : ∀ n, n < model.stages → ∀ (dh : History.{0,0} model.DrawPool n)
      (u : History.{0,0} model.UniformPool n), TwoStageRegular model c n dh u) :
    twoModelValue.{v,0,0} model c d tableC tableD shiftC shiftD 0 (PUnit.unit, PUnit.unit) ^
        (2 ^ upperDirectionTotal model.directions model.stages) ≤
      (causalJointLaw.{0,0,0,0} model.uniforms model.kernel model.stages).real
        (twoModelValue model c d tableC tableD shiftC shiftD model.stages) +
          upperIterationError model.directions (fun n => 2 * c * model.errorConstant n)
            model.stages / model.radix := by
  have hc0 : (0 : ℝ) ≤ 2 * c := by positivity
  apply causal_elimination_inverse_radix model.uniforms model.kernel model.directions
    (fun n => 2 * c * model.errorConstant n)
    (fun n => mul_nonneg hc0 (model.errorConstant_nonneg n))
    (show (0 : ℝ) ≤ (model.radix : ℝ) from Nat.cast_nonneg _)
    (twoModelValue model c d tableC tableD shiftC shiftD)
    (twoModelValue_bounds model c d tableC tableD shiftC shiftD hQ hbound) model.stages
  intro n hn h
  have reg := hregular n hn h.1 h.2
  have hstep := two_stage_elimination model c d hd hdc tableC tableD shiftC shiftD n hn h.1 h.2 reg
    (fun j hj => hQ j (Finset.mem_filter.1 hj).1)
    (fun j hj => hbound j (Finset.mem_filter.1 hj).1) (hunit n hn)
  exact hstep.trans
    (add_le_add (le_refl _) (twoStageError_le model c d hd hdc n h.1 h.2 reg.regular.interval))

end GelfondSarnak.AutomaticOrbits
