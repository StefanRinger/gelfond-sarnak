import GelfondSarnak.GRH.LinearMinorRationalSum
import GelfondSarnak.GRH.LinearMinorDistances
import GelfondSarnak.GRH.LinearMinorTypeI

/-!
# Actual Type-II correlations for the linear minor arcs

The product cutoff remains inside the common column interval. Its exact
linear phase is bounded by the geometric kernel. Difference multiplicities
and the proved rational packing estimate then give the classical four-term
correlation bound, with an explicit absolute constant.
-/

set_option autoImplicit false
open scoped BigOperators ComplexConjugate

namespace GelfondSarnak.GRH

noncomputable section

/-- Paper: a:linear-minor. The common product cutoff of two rows is
still an actual order-connected column interval. -/
theorem linear_correlation_indices_ordConnected {X : ℝ}
    (interval : Arithmetic.SummationInterval X) (Y first second : ℕ) :
    Set.OrdConnected (((Finset.Ico Y (2 * Y)).filter
      (fun n => first * n ∈ interval.indices ∧ second * n ∈ interval.indices)) : Set ℕ) := by
  refine ⟨fun a ha b hb c hc => ?_⟩
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at ha hb ⊢
  refine ⟨⟨ha.1.1.trans hc.1, hc.2.trans_lt hb.1.2⟩, ?_, ?_⟩
  · exact interval.orderConnected.out ha.2.1 hb.2.1
      ⟨Nat.mul_le_mul_left first hc.1, Nat.mul_le_mul_left first hc.2⟩
  · exact interval.orderConnected.out ha.2.2 hb.2.2
      ⟨Nat.mul_le_mul_left second hc.1, Nat.mul_le_mul_left second hc.2⟩

/-- Paper: a:linear-minor. The common constant phase cancels exactly
in the genuine product-cutoff correlation. -/
theorem linear_productCutoff_correlation {X : ℝ}
    (interval : Arithmetic.SummationInterval X) (Y first second : ℕ) (alpha beta : ℝ) :
    Arithmetic.rowCorrelation (Finset.Ico Y (2 * Y))
      (Arithmetic.productCutoffKernel (fun n => e (alpha * (n : ℝ) + beta))
        (interval.indices : Set ℕ)) first second =
      ∑ n ∈ (Finset.Ico Y (2 * Y)).filter
          (fun n => first * n ∈ interval.indices ∧ second * n ∈ interval.indices),
        e ((alpha * ((first : ℝ) - second)) * (n : ℝ)) := by
  rw [Arithmetic.productCutoff_correlation]
  simp only [Finset.mem_coe]
  apply Finset.sum_congr rfl
  intro n _
  rw [← e_neg, ← e_add]
  congr 1
  push_cast
  ring

/-- Paper: a:linear-minor. Every actual correlation is bounded by the
capped reciprocal circle-distance kernel, including diagonal rows. -/
theorem norm_linear_productCutoff_correlation_le {X : ℝ}
    (interval : Arithmetic.SummationInterval X) (Y first second : ℕ) (alpha beta : ℝ) :
    ‖Arithmetic.rowCorrelation (Finset.Ico Y (2 * Y))
      (Arithmetic.productCutoffKernel (fun n => e (alpha * (n : ℝ) + beta))
        (interval.indices : Set ℕ)) first second‖ ≤
      linearMinorKernel (Y : ℝ) (alpha * ((first : ℝ) - second)) := by
  classical
  let indices := (Finset.Ico Y (2 * Y)).filter
    (fun n => first * n ∈ interval.indices ∧ second * n ∈ interval.indices)
  let slope : ℝ := alpha * ((first : ℝ) - second)
  rw [linear_productCutoff_correlation]
  change ‖∑ n ∈ indices, e (slope * (n : ℝ))‖ ≤ linearMinorKernel (Y : ℝ) slope
  have hcard : indices.card ≤ Y := by
    have h := Finset.card_le_card (Finset.filter_subset
      (fun n => first * n ∈ interval.indices ∧ second * n ∈ interval.indices)
      (Finset.Ico Y (2 * Y)))
    change indices.card ≤ (Finset.Ico Y (2 * Y)).card at h
    rw [Nat.card_Ico] at h
    omega
  have htrivial : ‖∑ n ∈ indices, e (slope * (n : ℝ))‖ ≤ (Y : ℝ) := by
    calc
      _ ≤ ∑ _n ∈ indices, (1 : ℝ) := by
        simpa only [norm_e] using (norm_sum_le indices (fun n => e (slope * (n : ℝ))))
      _ = (indices.card : ℝ) := by simp
      _ ≤ _ := by exact_mod_cast hcard
  by_cases hzero : circleNorm slope = 0
  · simpa only [linearMinorKernel, truncatedReciprocal, if_pos hzero] using htrivial
  · have hslope : 0 < circleNorm slope := lt_of_le_of_ne (circleNorm_nonneg _) (Ne.symm hzero)
    have hgeometric := linear_sum_ordConnected_le indices
      (linear_correlation_indices_ordConnected interval Y first second) slope 0 hslope
    simp only [add_zero] at hgeometric
    have hinverse : 1 / (2 * circleNorm slope) ≤ (circleNorm slope)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le hslope
        (show circleNorm slope ≤ 2 * circleNorm slope by linarith)
    simp only [linearMinorKernel, truncatedReciprocal, if_neg hzero]
    exact le_min htrivial (hgeometric.trans hinverse)

/-- Paper: a:linear-minor. The actual row-pair correlation sum is
controlled by twice the row count times the one-dimensional kernel mass. -/
theorem linear_correlation_sum_le_kernel_sum {X : ℝ}
    (interval : Arithmetic.SummationInterval X) (M Y : ℕ) (alpha beta : ℝ) :
    (∑ first ∈ Finset.Ico M (2 * M), ∑ second ∈ Finset.Ico M (2 * M),
      ‖Arithmetic.rowCorrelation (Finset.Ico Y (2 * Y))
        (Arithmetic.productCutoffKernel (fun n => e (alpha * (n : ℝ) + beta))
          (interval.indices : Set ℕ)) first second‖) ≤
      2 * (M : ℝ) * (∑ distance ∈ Finset.range (M + 1),
        linearMinorKernel (Y : ℝ) (alpha * (distance : ℝ))) := by
  have hcard : (Finset.Ico M (2 * M)).card = M := by rw [Nat.card_Ico]; omega
  calc
    _ ≤ ∑ first ∈ Finset.Ico M (2 * M),
        2 * (∑ distance ∈ Finset.range (M + 1),
          linearMinorKernel (Y : ℝ) (alpha * (distance : ℝ))) := by
      apply Finset.sum_le_sum
      intro first hfirst
      apply (Finset.sum_le_sum (fun second _ =>
        norm_linear_productCutoff_correlation_le interval Y first second alpha beta)).trans
      exact linearMinorKernel_row_sum_le (Y : ℝ) alpha (Nat.cast_nonneg Y) M first hfirst
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, hcard]; ring

/-- Paper: a:linear-minor. The genuine rational approximation gives
the exact half-denominator block bound for the full Type-II correlation sum. -/
theorem linear_minor_rational_correlation_blocks (approximation : ℚ)
    (hdenominator : 2 ≤ approximation.den) (alpha beta : ℝ)
    (happroximation : |alpha - (approximation : ℝ)| ≤ 1 / (approximation.den : ℝ) ^ 2)
    {X : ℝ} (interval : Arithmetic.SummationInterval X) (M Y : ℕ) :
    (∑ first ∈ Finset.Ico M (2 * M), ∑ second ∈ Finset.Ico M (2 * M),
      ‖Arithmetic.rowCorrelation (Finset.Ico Y (2 * Y))
        (Arithmetic.productCutoffKernel (fun n => e (alpha * (n : ℝ) + beta))
          (interval.indices : Set ℕ)) first second‖) ≤
      2 * (M : ℝ) * ((M / (approximation.den / 2) + 1 : ℕ) : ℝ) *
        (4 * (Y : ℝ) + 8 * (approximation.den : ℝ) *
          (1 + Real.log (approximation.den : ℝ))) := by
  have hsum := rational_linear_kernel_sum_le approximation hdenominator alpha happroximation
    (Y : ℝ) (Nat.cast_nonneg Y) (Finset.range (M + 1)) M
    (fun n hn => by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hn)
  calc
    _ ≤ 2 * (M : ℝ) * (∑ distance ∈ Finset.range (M + 1),
        linearMinorKernel (Y : ℝ) (alpha * (distance : ℝ))) :=
      linear_correlation_sum_le_kernel_sum interval M Y alpha beta
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hsum
        (show (0 : ℝ) ≤ 2 * (M : ℝ) by positivity)

/-- Paper: a:linear-minor. The exact quotient-block expression has the
classical four-term form, with one explicit absolute constant. -/
theorem linear_minor_block_expression_le (denominator M Y : ℕ)
    (hdenominator : 2 ≤ denominator) (hM : 1 ≤ M) (hY : 1 ≤ Y) :
    2 * (M : ℝ) * ((M / (denominator / 2) + 1 : ℕ) : ℝ) *
        (4 * (Y : ℝ) + 8 * (denominator : ℝ) * (1 + Real.log (denominator : ℝ))) ≤
      48 * (1 + Real.log (denominator : ℝ)) * (M : ℝ) ^ 2 * (Y : ℝ) *
        ((denominator : ℝ)⁻¹ + (M : ℝ)⁻¹ + (Y : ℝ)⁻¹ +
          (denominator : ℝ) / ((M : ℝ) * (Y : ℝ))) := by
  have hr : (0 : ℝ) < denominator := by exact_mod_cast (show 0 < denominator by omega)
  have hMr : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hYr : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have hlog : 0 ≤ Real.log (denominator : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ denominator by omega))
  have hblocks := half_denominator_block_count_le denominator M hdenominator
  have hmass : 4 * (Y : ℝ) + 8 * (denominator : ℝ) * (1 + Real.log (denominator : ℝ)) ≤
      8 * ((Y : ℝ) + (denominator : ℝ)) * (1 + Real.log (denominator : ℝ)) := by
    nlinarith [mul_nonneg hYr.le hlog]
  calc
    _ ≤ 2 * (M : ℝ) * (3 * ((M : ℝ) / (denominator : ℝ) + 1)) *
        (8 * ((Y : ℝ) + (denominator : ℝ)) * (1 + Real.log (denominator : ℝ))) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hblocks (by positivity)) hmass
        (by positivity) (by positivity)
    _ = _ := by
      field_simp [hr.ne', hMr.ne', hYr.ne']
      <;> ring

/-- Paper: a:linear-minor. The actual product-cutoff Type-II
correlations satisfy the classical rational four-term estimate. Every
correlation and every endpoint is retained in the statement. -/
theorem linear_minor_rational_correlation_bound (approximation : ℚ)
    (hdenominator : 2 ≤ approximation.den) (alpha beta : ℝ)
    (happroximation : |alpha - (approximation : ℝ)| ≤ 1 / (approximation.den : ℝ) ^ 2)
    {X : ℝ} (interval : Arithmetic.SummationInterval X) (M Y : ℕ)
    (hM : 1 ≤ M) (hY : 1 ≤ Y) :
    (∑ first ∈ Finset.Ico M (2 * M), ∑ second ∈ Finset.Ico M (2 * M),
      ‖Arithmetic.rowCorrelation (Finset.Ico Y (2 * Y))
        (Arithmetic.productCutoffKernel (fun n => e (alpha * (n : ℝ) + beta))
          (interval.indices : Set ℕ)) first second‖) ≤
      48 * (1 + Real.log (approximation.den : ℝ)) * (M : ℝ) ^ 2 * (Y : ℝ) *
        ((approximation.den : ℝ)⁻¹ + (M : ℝ)⁻¹ + (Y : ℝ)⁻¹ +
          (approximation.den : ℝ) / ((M : ℝ) * (Y : ℝ))) := by
  exact (linear_minor_rational_correlation_blocks approximation hdenominator alpha beta
    happroximation interval M Y).trans
    (linear_minor_block_expression_le approximation.den M Y hdenominator hM hY)

end
end GelfondSarnak.GRH
