module

public import GelfondSarnak.Local.OriginalUpperRegular
public import GelfondSarnak.Local.UpperErrorBudget

@[expose] public section

/-! # A fixed total upper-elimination constant for the original data -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators
namespace GelfondSarnak.Local
open Parameters Targets Probability Filter

/-- The largest original base, fixed before the scale or frequency. -/
def originalUpperBaseCap {shape : LocalShape} : ℕ := Finset.univ.sup shape.base

/-- A fixed coefficient dominating the actual error at each original upper stage. -/
def originalUpperErrorConstant {shape : LocalShape} (fixed : LocalFixed shape) (n : ℕ) : ℝ :=
  ((upperStageCopyCap (localWindowCap fixed) shape.twistDegree n * localWindowCap fixed : ℕ) : ℝ) *
    (2 : ℝ) ^ (originalUpperDirections fixed n - 1) * 160 * ((shape.degree : ℝ) + 1) *
      (2 * ((leafCount fixed + 1 + shape.degree) ^ shape.degree : ℕ) + originalUpperBaseCap (shape := shape)) +
    6 * ((2 : ℝ) ^ originalUpperDirections fixed n - 1)

/-- The fixed complete error coefficient of the original nonlinear upper iteration. -/
def originalUpperTotalError {shape : LocalShape} (fixed : LocalFixed shape) : ℝ :=
  upperIterationError (originalUpperDirections fixed) (originalUpperErrorConstant fixed) (leafCount fixed)

/-- Paper: b:sp-iteration. Enlarging stage error coefficients enlarges the exact finite Jensen
error. -/
theorem upperIterationError_mono (directions : ℕ → ℕ) {c C : ℕ → ℝ}
    (h : ∀ n, c n ≤ C n) (n : ℕ) : upperIterationError directions c n ≤ upperIterationError directions C n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left ih (by positivity)) (h n)

/-- Paper: b:sp-iteration. Every fixed original error coefficient is nonnegative. -/
theorem originalUpperErrorConstant_nonneg {shape : LocalShape} (fixed : LocalFixed shape) (n : ℕ) :
    0 ≤ originalUpperErrorConstant fixed n := by
  have hh : (1 : ℝ) ≤ 2 ^ originalUpperDirections fixed n := one_le_pow₀ (by norm_num)
  unfold originalUpperErrorConstant
  positivity

/-- Paper: b:sp-iteration. The complete original coefficient is nonnegative and independent of all
data, frequencies and scales. -/
theorem originalUpperTotalError_nonneg {shape : LocalShape} (fixed : LocalFixed shape) :
    0 ≤ originalUpperTotalError fixed :=
  upperIterationError_nonneg _ _ (originalUpperErrorConstant_nonneg fixed) _

/-- Paper: b:sp-iteration. The actual original model's exact stage error is controlled uniformly by
its fixed tree parameters. -/
theorem originalUpperModel_errorConstant_le {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (weights : LocalWeights shape) (datum : LocalDatum shape) (x : ℕ → ℤ)
    (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
    (hcap : ∀ a, localUpperHeight fixed (localEpsilon fixed) N a ≤ localHeightCap fixed) (n : ℕ) :
    (originalUpperModel fixed hs grid weights datum x hQ).errorConstant n ≤ originalUpperErrorConstant fixed n := by
  let model := originalUpperModel fixed hs grid weights datum x hQ
  have hw : model.windows.card ≤ localWindowCap fixed :=
    window_family_card_le fixed _ (fun label => hcap label.2.1)
  have hb : model.comparisonCap ≤ originalUpperBaseCap (shape := shape) := by
    apply Finset.sup_le
    intro j _
    exact Finset.le_sup (s := (Finset.univ : Finset (Fin shape.baseCount))) (f := shape.base) (Finset.mem_univ j.1.2.1)
  have hc : Fintype.card (UpperCopyIndex model.directions n) =
      upperStageCopyCap (localWindowCap fixed) shape.twistDegree n := by
    rw [upperCopyIndex_card, upperStageCopyCap_eq_twoPow]
    rfl
  change model.errorConstant n ≤ _
  unfold UpperIterationModel.errorConstant
  rw [hc]
  unfold originalUpperErrorConstant
  apply add_le_add _ le_rfl
  apply mul_le_mul
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.mul_le_mul_left (upperStageCopyCap (localWindowCap fixed) shape.twistDegree n) hw
  · exact_mod_cast Nat.add_le_add_left hb (2 * model.monomialCap)
  · positivity
  · positivity

/-- Paper: b:sp-iteration. Under the actual affine forms, the original nonlinear sampling process
has the exact desired upper moment bound with one constant fixed before every frequency and scale.
-/
theorem originalUpperModel_iteration {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (weights : LocalWeights shape) (datum : LocalDatum shape) (x : ℕ → ℤ)
    (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
    (hcap : ∀ a, localUpperHeight fixed (localEpsilon fixed) N a ≤ localHeightCap fixed)
    (hregular : ∀ n, n < leafCount fixed →
      ∀ (d : History.{0,0} (originalUpperModel fixed hs grid weights datum x hQ).DrawPool n)
        (u : History.{0,0} (originalUpperModel fixed hs grid weights datum x hQ).UniformPool n),
      (originalUpperModel fixed hs grid weights datum x hQ).StageRegular n d u) :
    let model := originalUpperModel fixed hs grid weights datum x hQ
    model.value.{0,0,0} 0 (PUnit.unit, PUnit.unit) ^
        (2 ^ upperDirectionTotal (originalUpperDirections fixed) (leafCount fixed)) ≤
      (causalJointLaw.{0,0,0,0} model.uniforms model.kernel (leafCount fixed)).real (model.value (leafCount fixed)) +
        originalUpperTotalError fixed / localRadix fixed (localEpsilon fixed) N := by
  let model := originalUpperModel fixed hs grid weights datum x hQ
  have h := model.original_causal_upper_iteration hregular
  have herror := upperIterationError_mono (originalUpperDirections fixed)
    (originalUpperModel_errorConstant_le fixed hs grid weights datum x hQ hcap) (leafCount fixed)
  exact h.trans (add_le_add le_rfl (div_le_div_of_nonneg_right herror
    (show (0 : ℝ) ≤ (localRadix fixed (localEpsilon fixed) N : ℝ) from Nat.cast_nonneg _)))

end GelfondSarnak.Local
