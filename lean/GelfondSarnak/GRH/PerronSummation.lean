import GelfondSarnak.GRH.PerronSeries
import GelfondSarnak.GRH.Unsmoothing

/-!
# Perron inversion as an actual finite triangular sum

The endpoint term is treated exactly; no nonintegrality convention is
needed. At integer cutoffs the integral equals the finite triangular
sum used by the discrete unsmoothing identity.
-/

set_option autoImplicit false

open Complex MeasureTheory
open scoped BigOperators Classical

namespace GelfondSarnak.GRH

noncomputable section

/-- Paper: a:grh-progression. A scalar factor passes through the
normalized vertical integral. -/
theorem normalizedVerticalIntegral_const_mul (scalar : ℂ) (f : ℂ → ℂ) (sigma : ℝ) :
    normalizedVerticalIntegral (fun s => scalar * f s) sigma =
      scalar * normalizedVerticalIntegral f sigma := by
  simp only [normalizedVerticalIntegral, verticalIntegral, integral_const_mul]
  ring

/-- Paper: a:grh-progression. Every positive-index Perron summand has
its exact triangular weight, including at the cutoff itself. -/
theorem perron_term_triangle (coefficients : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0)
    {scale sigma : ℝ} (hscale : 0 < scale) (hsigma : 1 / 2 ≤ sigma) :
    normalizedVerticalIntegral
      (fun s => LSeries.term coefficients s n * perronKernel scale s) sigma =
        coefficients n * triangleWeight ((n : ℝ) / scale) := by
  have hnpositive : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have heq : (fun s => LSeries.term coefficients s n * perronKernel scale s) =
      (fun s => coefficients n * perronKernel (scale / (n : ℝ)) s) := by
    funext s
    exact perron_term_kernel coefficients hn hscale s
  rw [heq, normalizedVerticalIntegral_const_mul,
    perron_inversion (div_pos hscale hnpositive) hsigma]
  congr 2
  field_simp

/-- Paper: a:grh-progression. The Perron integral equals the actual
finite triangular sum, with no excluded integer endpoint. -/
theorem perron_triangular_sum (coefficients : ℕ → ℂ) (hzero : coefficients 0 = 0)
    {N : ℕ} (hN : 0 < N) {sigma : ℝ} (hsigma : 1 / 2 ≤ sigma)
    (hsummable : LSeriesSummable coefficients (sigma : ℂ)) :
    normalizedVerticalIntegral (fun s => LSeries coefficients s * perronKernel (N : ℝ) s)
      sigma = (N : ℂ)⁻¹ * triangularPartialSum coefficients N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [perron_series_interchange coefficients hNr hsigma hsummable]
  calc
    _ = ∑ n ∈ Finset.range N, normalizedVerticalIntegral
        (fun s => LSeries.term coefficients s n * perronKernel (N : ℝ) s) sigma := by
      apply tsum_eq_sum
      intro n hn
      have hnN : N ≤ n := by simpa only [Finset.mem_range, not_lt] using hn
      have hnpositive : 0 < n := hN.trans_le hnN
      rw [perron_term_triangle coefficients hnpositive.ne' hNr hsigma]
      have hratio : (1 : ℝ) ≤ (n : ℝ) / N := by
        apply (le_div_iff₀ hNr).mpr
        simpa only [one_mul] using (show (N : ℝ) ≤ n from by exact_mod_cast hnN)
      simp [triangleWeight, max_eq_right (sub_nonpos.mpr hratio)]
    _ = (N : ℂ)⁻¹ * triangularPartialSum coefficients N := by
      rw [triangularPartialSum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      by_cases hnzero : n = 0
      · subst n
        simp [hzero, normalizedVerticalIntegral, verticalIntegral]
      · rw [perron_term_triangle coefficients hnzero hNr hsigma]
        have hnN : (n : ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.mp hn).le
        have hratio : (n : ℝ) / N ≤ 1 := (div_le_one hNr).mpr hnN
        rw [triangleWeight, max_eq_left (sub_nonneg.mpr hratio)]
        push_cast
        field_simp <;> ring

end

end GelfondSarnak.GRH
