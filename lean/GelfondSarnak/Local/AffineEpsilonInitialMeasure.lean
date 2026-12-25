import GelfondSarnak.Local.AffineInitialMeasure

/-! # The unchanged initial original measure at the supplied epsilon

Only the actual inner mean reads epsilon. The original data measure and
its original outer interval and pair kernel remain unchanged.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets Probability

/-- Paper: b:local-window. At the actual supplied epsilon,
the allowed data-measurable amplitude is absorbed before integration
under the unchanged original data measure. No conditional normalization
or replacement of the original outer interval occurs. -/
theorem affine_target_initial_integral_atEpsilon {shape : LocalShape}
    (fixed : LocalFixed shape) (epsilon : ℝ) {N : ℝ}
    (weights : LocalWeights shape) {count : ℕ} (data : LocalData shape count)
    {δ : Type*} [Fintype δ] [MeasurableSpace δ] [MeasurableSingletonClass δ]
    (kernel : Fin count → Fin (localOuterLength N) → FiniteLaw δ)
    (hZ : 0 < localOuterLength N) (amplitude : Fin count → ℂ)
    (hamp : ∀ i, ‖amplitude i‖ ≤ 1) :
    localContractionQuantity fixed epsilon N weights data amplitude ≤
      ∫ p, ‖localInnerMean fixed epsilon N weights (data.datum p.1)‖
        ∂affineExtendedMeasure data kernel := by
  rw [affineExtendedMeasure_data_integral data kernel hZ
    (fun i => ‖localInnerMean fixed epsilon N weights (data.datum i)‖)]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (data.mass_nonneg i)
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (hamp i) (norm_nonneg _)).trans_eq (one_mul _)

end GelfondSarnak.Local
