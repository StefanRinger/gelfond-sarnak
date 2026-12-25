module

public import GelfondSarnak.Local.AffineExtendedMeasure
public import GelfondSarnak.Local.AffineOriginalTerminal

@[expose] public section

/-! # The original affine target and moments under its unchanged data measure -/

set_option autoImplicit false
noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets Probability

/-- Paper: original data measures in b:local-window. Both original
sampling levels integrate out exactly on a data-only observable. -/
theorem affineExtendedMeasure_data_integral {shape : LocalShape} {N : ℝ} {count : ℕ}
    {δ : Type*} [Fintype δ] [MeasurableSpace δ] [MeasurableSingletonClass δ]
    (data : LocalData shape count)
    (kernel : Fin count → Fin (localOuterLength N) → FiniteLaw δ)
    (hZ : 0 < localOuterLength N) (f : Fin count → ℝ) :
    (∫ p, f p.1 ∂affineExtendedMeasure data kernel) = ∑ i, data.mass i * f i := by
  rw [affineExtendedMeasure_integral]
  have hZr : (localOuterLength N : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hZ
  simp only [FiniteLaw.real_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  field_simp

/-- Paper: b:local-window. The original complete double mean is
bounded by one for every datum and all digit weights. -/
theorem localInnerMean_norm_le {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N : ℝ) (weights : LocalWeights shape) (datum : LocalDatum shape) :
    ‖localInnerMean fixed epsilon N weights datum‖ ≤ 1 := by
  rw [localInnerMean_eq_original]
  exact norm_intervalMean_le _ _ _ (norm_originalInnerAt_le fixed epsilon N weights datum)

/-- Paper: b:local-window. The original allowed data-measurable
amplitude is absorbed before integrating over the unchanged affine measure. -/
theorem affine_target_initial_integral {shape : LocalShape} (fixed : LocalFixed shape)
    {N : ℝ} (weights : LocalWeights shape) {count : ℕ} (data : LocalData shape count)
    {δ : Type*} [Fintype δ] [MeasurableSpace δ] [MeasurableSingletonClass δ]
    (kernel : Fin count → Fin (localOuterLength N) → FiniteLaw δ)
    (hZ : 0 < localOuterLength N) (amplitude : Fin count → ℂ)
    (hamp : ∀ i, ‖amplitude i‖ ≤ 1) :
    localContractionQuantity fixed (localEpsilon fixed) N weights data amplitude ≤
      ∫ p, ‖localInnerMean fixed (localEpsilon fixed) N weights (data.datum p.1)‖
        ∂affineExtendedMeasure data kernel := by
  rw [affineExtendedMeasure_data_integral data kernel hZ
    (fun i => ‖localInnerMean fixed (localEpsilon fixed) N weights (data.datum i)‖)]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (data.mass_nonneg i)
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (hamp i) (norm_nonneg _)).trans_eq (one_mul _)

/-- Paper: b:sp-iteration. Original affine moment estimates
integrate with the exact original outer normalization. The total error
is multiplied only by the original data mass. -/
theorem affine_extended_moment_integration {shape : LocalShape} {N : ℝ} {count : ℕ}
    {δ : Type*} [Fintype δ] [MeasurableSpace δ] [MeasurableSingletonClass δ]
    (data : LocalData shape count)
    (kernel : Fin count → Fin (localOuterLength N) → FiniteLaw δ)
    (hZ : 0 < localOuterLength N) (f : Fin count → ℝ)
    (terminal : Fin count → Fin (localOuterLength N) → δ → ℝ)
    (n : ℕ) {Q E M : ℝ} (hQ : 0 < Q) (hE : 0 ≤ E)
    (hmass : (∑ i, data.mass i) ≤ M)
    (hmoment : ∀ i, 0 < data.mass i → f i ^ n ≤
      ((∑ x : Fin (localOuterLength N), (kernel i x).real (terminal i x)) / localOuterLength N) + E / Q) :
    (∫ p, f p.1 ^ n ∂affineExtendedMeasure data kernel) ≤
      (∫ p, terminal p.1 p.2.1 p.2.2 ∂affineExtendedMeasure data kernel) + M * E / Q := by
  rw [affineExtendedMeasure_data_integral data kernel hZ (fun i => f i ^ n), affineExtendedMeasure_integral]
  have heach (i : Fin count) : data.mass i * f i ^ n ≤
      data.mass i * (((∑ x : Fin (localOuterLength N), (kernel i x).real (terminal i x)) / localOuterLength N) + E / Q) := by
    by_cases hz : data.mass i = 0
    · simp [hz]
    exact mul_le_mul_of_nonneg_left (hmoment i (lt_of_le_of_ne (data.mass_nonneg i) (Ne.symm hz)))
      (data.mass_nonneg i)
  apply (Finset.sum_le_sum (fun i _ => heach i)).trans
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  refine add_le_add le_rfl ?_
  simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_right hmass (div_nonneg hE hQ.le)

end GelfondSarnak.Local
