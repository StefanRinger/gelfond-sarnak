import GelfondSarnak.GRH.PerronTransfer
import GelfondSarnak.GRH.PerronPole

/-!
# The actual principal main term in triangular Perron transfer

The simple pole is integrated explicitly on the original line. Only its
holomorphic remainder is shifted. The resulting finite main term is the
same quadratic polynomial used in discrete centered unsmoothing.
-/

set_option autoImplicit false

open Complex MeasureTheory Set

namespace GelfondSarnak.GRH

noncomputable section

/-- Paper: a:grh-progression. Addition under the normalized vertical
integral requires and retains the actual integrability of both summands. -/
theorem normalizedVerticalIntegral_add (f g : ℂ → ℂ) (sigma : ℝ)
    (hf : Integrable (fun height : ℝ => f ((sigma : ℂ) + (height : ℂ) * Complex.I)))
    (hg : Integrable (fun height : ℝ => g ((sigma : ℂ) + (height : ℂ) * Complex.I))) :
    normalizedVerticalIntegral (fun s => f s + g s) sigma =
      normalizedVerticalIntegral f sigma + normalizedVerticalIntegral g sigma := by
  simp only [normalizedVerticalIntegral, verticalIntegral, integral_add hf hg]
  ring

/-- Paper: a:grh-progression. The explicit pole integral at an integer
endpoint equals exactly the normalized discrete quadratic main term. -/
theorem perron_pole_triangular_value (residue : ℂ) {N : ℕ} (hN : 0 < N) :
    (N : ℂ) * (residue * normalizedVerticalIntegral
      (fun s => perronKernel (N : ℝ) s / (s - 1)) 2) = triangularMainTerm residue N := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from hN)
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [perron_pole_value (sigma := (2 : ℝ)) hNr (by norm_num), triangularMainTerm]
  push_cast
  field_simp <;> ring

/-- Paper: a:grh-progression. A genuine continued Dirichlet series
with one explicit principal pole yields the exact centered triangular
estimate. -/
theorem perron_triangular_centered_bound (coefficients : ℕ → ℂ) (f : ℂ → ℂ)
    (residue : ℂ) (hzero : coefficients 0 = 0) {N : ℕ} (hN : 0 < N) {left bound : ℝ}
    (hleft : 1 / 2 ≤ left) (horder : left ≤ 2) (hbound : 0 ≤ bound)
    (hsummable : LSeriesSummable coefficients (2 : ℂ))
    (hidentification : ∀ s : ℂ, s.re = 2 →
      LSeries coefficients s = f s + residue / (s - 1))
    (hdifferentiable : ∀ s : ℂ, s.re ∈ Icc left 2 → DifferentiableAt ℂ f s)
    (estimate : ∀ s : ℂ, s.re ∈ Icc left 2 →
      ‖f s‖ ≤ bound * (2 + |s.im|) ^ (4 / 5 : ℝ)) :
    ‖triangularPartialSum coefficients N - triangularMainTerm residue N‖ ≤
      perronContourConstant * bound * (N : ℝ) ^ (left + 1) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hNscale : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from hN)
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hcontinuous : Continuous (fun height : ℝ =>
      f ((2 : ℂ) + (height : ℂ) * Complex.I)) := by
    apply continuous_iff_continuousAt.mpr
    intro height
    exact (hdifferentiable _ (by simpa using (show (2 : ℝ) ∈ Icc left 2 from
      ⟨horder, le_rfl⟩))).continuousAt.comp
      ((show Continuous (fun t : ℝ => (2 : ℂ) + (t : ℂ) * Complex.I) by fun_prop).continuousAt)
  have hfintegrable := integrable_perron_product hNr (by norm_num : (1 / 2 : ℝ) ≤ 2)
    hbound hcontinuous (fun height => by
      simpa using estimate ((2 : ℂ) + (height : ℂ) * Complex.I)
        (by simpa using (show (2 : ℝ) ∈ Icc left 2 from ⟨horder, le_rfl⟩)))
  have hpoleintegrable := (perron_pole_integrable hNr (by norm_num : (2 : ℝ) ≤ 2)).const_mul residue
  have heq := normalizedVerticalIntegral_congr
    (fun s => LSeries coefficients s * perronKernel (N : ℝ) s)
    (fun s => f s * perronKernel (N : ℝ) s + residue * (perronKernel (N : ℝ) s / (s - 1))) 2
    (fun height => by rw [hidentification _ (by simp)]; ring)
  have hsum : triangularPartialSum coefficients N = (N : ℂ) *
      normalizedVerticalIntegral (fun s => LSeries coefficients s * perronKernel (N : ℝ) s) 2 := by
    rw [perron_triangular_sum coefficients (sigma := (2 : ℝ)) hzero hN (by norm_num) hsummable]
    field_simp
  have hcentered : triangularPartialSum coefficients N - triangularMainTerm residue N =
      (N : ℂ) * normalizedVerticalIntegral (fun s => f s * perronKernel (N : ℝ) s) 2 := by
    rw [hsum, heq, normalizedVerticalIntegral_add _ _ 2 hfintegrable hpoleintegrable,
      normalizedVerticalIntegral_const_mul, mul_add, perron_pole_triangular_value residue hN]
    ring
  rw [hcentered, perron_contour_shift hleft horder hNscale hbound hdifferentiable estimate,
    norm_mul, Complex.norm_natCast]
  calc
    _ ≤ (N : ℝ) * (perronContourConstant * bound * (N : ℝ) ^ left) :=
      mul_le_mul_of_nonneg_left
        (norm_normalized_vertical_perron_le hNr hleft hbound (fun height => by
          simpa using estimate ((left : ℂ) + (height : ℂ) * Complex.I)
            (by simpa using (show left ∈ Icc left 2 from ⟨le_rfl, horder⟩)))) hNr.le
    _ = _ := by rw [Real.rpow_add_one hNr.ne']; ring

end

end GelfondSarnak.GRH
