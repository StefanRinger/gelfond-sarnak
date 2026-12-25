module

public import GelfondSarnak.Drawing.Upper.AffineLaw
public import GelfondSarnak.Parameters.FinalTreeValues

@[expose] public section

/-! # The affine root branch uses the original local hypotheses and leaf lengths -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Drawing

open Classical Targets Parameters

/-- Paper: b:sp-root, b:sp-inherit. The original affine root hypotheses supply exactly the mixed
tests required by the actual one-tent law, including a zero discarded-slope index. -/
theorem local_affine_upper_tests {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) (datum : LocalDatum shape)
    (hs : shape.degree = 1) (hroot : LocalRootTests grid datum)
    (group : Fin shape.groups) (a : Fin shape.baseCount) (height : ℕ)
    (hlo : grid.lowerHeight a < height) (hhi : height ≤ localUpperHeight fixed epsilon N a) :
    AffineUpperTests (localRadix fixed epsilon N)
      (datum.leading group / (localBaseRadix fixed epsilon N a : ℝ) ^ height)
      (datum.leading fixed.reference.1 / grid.targetModulus) := by
  have hr := hroot
  rw [LocalRootTests, if_pos hs] at hr
  intro k l hk hl hlbound
  have hh := hr.2 group a height hlo hhi k l (by exact_mod_cast hk)
    (by exact_mod_cast hl) (by exact_mod_cast hlbound)
  rw [Real.rpow_neg (Nat.cast_nonneg _)]
  simp only [Real.rpow_ofNat]
  convert hh using 1
  congr 1
  simp only [localRootExpression, hr.1, hs, Nat.cast_one, one_pow, one_mul]
  ring

/-- Paper: b:sp-inherit. For degree one, every actual leaf length and every original upper label
admit one genuine law with the required cancellation support, Fourier domination and uniform
target-arc discrepancy. -/
theorem local_affine_upper_draw {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) (datum : LocalDatum shape)
    (hs : shape.degree = 1) (hroot : LocalRootTests grid datum)
    (hQ : 4 ≤ localRadix fixed epsilon N)
    (group : Fin shape.groups) (a : Fin shape.baseCount) (height : ℕ)
    (hlo : grid.lowerHeight a < height) (hhi : height ≤ localUpperHeight fixed epsilon N a)
    (e : ℕ) :
    ∃ law : FiniteLaw (Fin ((localRadix fixed epsilon N) ^
        (2 * leafDifferenceExponent shape.degree (leafCount fixed) e))),
      (∀ p p', 0 < law.weight p → 0 < law.weight p' →
        circleNorm (((p.val : ℝ) - p'.val) *
          (datum.leading group / (localBaseRadix fixed epsilon N a : ℝ) ^ height)) ≤
            2 / (localRadix fixed epsilon N : ℝ) ^ 2) ∧
      (∀ f, ‖law.complex f‖ ≤ (localRadix fixed epsilon N : ℝ) ^ 2 * linearPeak f) ∧
      (∀ constant : ℝ, ∀ arc : ArcSet,
        |law.real (fun p => if ((((p.val : ℝ) *
          (datum.leading fixed.reference.1 / grid.targetModulus) + constant : ℝ) : UnitAddCircle)) ∈ arc.carrier then 1 else 0) - arc.length| ≤
          5 * (localRadix fixed epsilon N : ℝ) ^ (-(4 : ℝ))) := by
  apply affine_upper_draw hQ _ _ _
    (local_affine_upper_tests grid datum hs hroot group a height hlo hhi)
  rw [Nat.cast_pow]
  apply pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ localRadix fixed epsilon N by omega))
  simpa only [hs] using affine_leaf_length_exponent (leafCount fixed) e

end GelfondSarnak.Drawing
