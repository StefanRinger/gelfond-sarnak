import GelfondSarnak.GRH.LinearMinorBudgets
import GelfondSarnak.GRH.LinearMinorTypeIICorrelations

/-! # The complete Type-II side of the linear minor arcs

The proof uses an actual Dirichlet approximant, the proved rational
correlation bound, and the original squared-norm bilinear normalization.
-/

set_option autoImplicit false

namespace GelfondSarnak.GRH

noncomputable section

open scoped BigOperators

/-- Paper: a:linear-minor. The actual product-cutoff correlations give
the full Type-II estimate, with absolute transfer constant 2048 and the
original square norm of the second coefficient sequence. -/
theorem linear_minor_typeII {X R alpha beta : ℝ} (hX : 3 ≤ X) (hR : 2 ≤ R)
    (minor : ∀ (numerator : ℤ) (modulus : ℕ), 1 ≤ modulus → (modulus : ℝ) ≤ R →
      R < |alpha - (numerator : ℝ) / (modulus : ℝ)| * X) :
    Arithmetic.TypeIIEstimate X (R ^ (1 / 16 : ℝ)) (linearMinorError X R) 2048
      (fun n => e (alpha * (n : ℝ) + beta)) := by
  classical
  have hXpos : 0 < X := by linarith
  obtain ⟨approximation, hr, hrupper, happroximation⟩ :=
    linear_minor_exists_approximation hXpos (by linarith) minor
  have hdenominator : 2 ≤ approximation.den := by
    have hdenominatorReal : (2 : ℝ) ≤ approximation.den := by linarith
    exact_mod_cast hdenominatorReal
  intro interval M Y hM hY hMU hYU hproduct hproductUpper a b habounded
  have hcorrelation := linear_minor_rational_correlation_bound approximation hdenominator
    alpha beta happroximation interval M Y hM hY
  have hbudget := linear_minor_rational_correlation_budget hX hR hr.le hrupper
    hMU.le hYU.le hproduct.le
  have hcorrelationBudget := hcorrelation.trans hbudget
  have hnorm := Arithmetic.bilinear_l2_normalization
    (Finset.Ico M (2 * M)) (Finset.Ico Y (2 * Y))
    (Arithmetic.productCutoffKernel
      (fun n => e (alpha * (n : ℝ) + beta)) (interval.indices : Set ℕ))
    a b 2048 (M : ℝ) (Y : ℝ) (linearMinorError X R)
    (by norm_num) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by unfold linearMinorError; positivity) habounded hcorrelationBudget
  simpa only [Arithmetic.typeIISum, Arithmetic.productCutoffKernel, Finset.mem_coe] using hnorm

end

end GelfondSarnak.GRH
