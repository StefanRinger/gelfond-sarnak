import GelfondSarnak.GRH.PerronShift
import GelfondSarnak.GRH.PerronSummation
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# From an actual continued Dirichlet series to a triangular estimate

The continuation, its holomorphy, and its sublinear strip growth are
explicit mathematical hypotheses of this generic analytic theorem.
For the three arithmetic weights they are supplied by the preceding
GRH modules.
-/

set_option autoImplicit false

open Complex MeasureTheory Set

namespace GelfondSarnak.GRH

noncomputable section

/-- The finite universal factor in the normalized shifted integral. -/
def perronContourConstant : ℝ :=
  ‖(1 / (2 * (Real.pi : ℂ) * Complex.I))‖ * 4 * perronHeightIntegral

/-- Paper: a:grh-progression. The Perron kernel is holomorphic on the
positive half-plane for every positive scale. -/
theorem differentiableAt_perronKernel {scale : ℝ} (hscale : 0 < scale)
    {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ (perronKernel scale) s := by
  have hsnonzero : s ≠ 0 := by intro heq; simp [heq] at hs
  have hsplus : s + 1 ≠ 0 := by
    intro heq
    have hre := congrArg Complex.re heq
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
    linarith
  unfold perronKernel
  exact (differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hscale.ne'))).div
    (differentiableAt_id.mul (differentiableAt_id.add_const (1 : ℂ)))
    (mul_ne_zero hsnonzero hsplus)

/-- Paper: a:grh-progression. Equality along one vertical line suffices
for equality of its normalized integral. -/
theorem normalizedVerticalIntegral_congr (f g : ℂ → ℂ) (sigma : ℝ)
    (heq : ∀ height : ℝ, f ((sigma : ℂ) + (height : ℂ) * Complex.I) =
      g ((sigma : ℂ) + (height : ℂ) * Complex.I)) :
    normalizedVerticalIntegral f sigma = normalizedVerticalIntegral g sigma := by
  have hi : (∫ height : ℝ, f ((sigma : ℂ) + (height : ℂ) * Complex.I)) =
      ∫ height : ℝ, g ((sigma : ℂ) + (height : ℂ) * Complex.I) :=
    integral_congr_ae (Filter.Eventually.of_forall heq)
  unfold normalizedVerticalIntegral verticalIntegral
  rw [hi]

/-- Paper: a:grh-progression. Holomorphy and the proved sublinear
height bound suffice for the complete Perron contour shift. -/
theorem perron_contour_shift {f : ℂ → ℂ} {left scale bound : ℝ}
    (hleft : 1 / 2 ≤ left) (horder : left ≤ 2) (hscale : 1 ≤ scale)
    (hbound : 0 ≤ bound)
    (hdifferentiable : ∀ s : ℂ, s.re ∈ Icc left 2 → DifferentiableAt ℂ f s)
    (estimate : ∀ s : ℂ, s.re ∈ Icc left 2 →
      ‖f s‖ ≤ bound * (2 + |s.im|) ^ (4 / 5 : ℝ)) :
    normalizedVerticalIntegral (fun s => f s * perronKernel scale s) 2 =
      normalizedVerticalIntegral (fun s => f s * perronKernel scale s) left := by
  have hscalePositive : 0 < scale := zero_lt_one.trans_le hscale
  have hcontinuous (sigma : ℝ) (hsigma : sigma ∈ Icc left 2) :
      Continuous (fun height : ℝ => f ((sigma : ℂ) + (height : ℂ) * Complex.I)) := by
    apply continuous_iff_continuousAt.mpr
    intro height
    exact (hdifferentiable _ (by simpa using hsigma)).continuousAt.comp
      ((show Continuous (fun t : ℝ => (sigma : ℂ) + (t : ℂ) * Complex.I) by fun_prop).continuousAt)
  have hestimate (sigma : ℝ) (hsigma : sigma ∈ Icc left 2) (height : ℝ) :
      ‖f ((sigma : ℂ) + (height : ℂ) * Complex.I)‖ ≤
        bound * (2 + |height|) ^ (4 / 5 : ℝ) := by
    simpa using estimate ((sigma : ℂ) + (height : ℂ) * Complex.I) (by simpa using hsigma)
  obtain ⟨htop, hbottom⟩ := horizontal_perron_products_tendsto_zero
    hscale horder hbound hestimate
  apply normalizedVerticalIntegral_eq_of_vanishing_sides _ left 2 _
    (integrable_perron_product hscalePositive hleft hbound
      (hcontinuous left ⟨le_rfl, horder⟩) (hestimate left ⟨le_rfl, horder⟩))
    (integrable_perron_product hscalePositive (by norm_num : (1 / 2 : ℝ) ≤ 2) hbound
      (hcontinuous 2 ⟨horder, le_rfl⟩) (hestimate 2 ⟨horder, le_rfl⟩)) htop hbottom
  intro height s hs
  have hsreal : s.re ∈ Icc left 2 := by
    have hre := hs.1
    simpa only [Set.mem_preimage, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_self,
      sub_zero, add_zero, uIcc_of_le horder] using hre
  exact ((hdifferentiable s hsreal).mul
    (differentiableAt_perronKernel hscalePositive (by linarith [hsreal.1]))).differentiableWithinAt

/-- Paper: a:grh-progression. The normalized shifted integral has a
uniform constant and retains exactly the shifted power of the scale. -/
theorem norm_normalized_vertical_perron_le {f : ℂ → ℂ} {scale sigma bound : ℝ}
    (hscale : 0 < scale) (hsigma : 1 / 2 ≤ sigma) (hbound : 0 ≤ bound)
    (estimate : ∀ height : ℝ, ‖f ((sigma : ℂ) + (height : ℂ) * Complex.I)‖ ≤
      bound * (2 + |height|) ^ (4 / 5 : ℝ)) :
    ‖normalizedVerticalIntegral (fun s => f s * perronKernel scale s) sigma‖ ≤
      perronContourConstant * bound * scale ^ sigma := by
  rw [normalizedVerticalIntegral, norm_mul]
  calc
    _ ≤ ‖(1 / (2 * (Real.pi : ℂ) * Complex.I))‖ *
        ((4 * bound * scale ^ sigma) * perronHeightIntegral) :=
      mul_le_mul_of_nonneg_left
        (norm_vertical_perron_product_le hscale hsigma hbound estimate) (norm_nonneg _)
    _ = _ := by unfold perronContourConstant; ring

/-- Paper: a:grh-progression. A genuine pole-free continued Dirichlet
series yields its quantitative finite triangular sum estimate. -/
theorem perron_triangular_bound (coefficients : ℕ → ℂ) (f : ℂ → ℂ)
    (hzero : coefficients 0 = 0) {N : ℕ} (hN : 0 < N) {left bound : ℝ}
    (hleft : 1 / 2 ≤ left) (horder : left ≤ 2) (hbound : 0 ≤ bound)
    (hsummable : LSeriesSummable coefficients (2 : ℂ))
    (hidentification : ∀ s : ℂ, s.re = 2 → LSeries coefficients s = f s)
    (hdifferentiable : ∀ s : ℂ, s.re ∈ Icc left 2 → DifferentiableAt ℂ f s)
    (estimate : ∀ s : ℂ, s.re ∈ Icc left 2 →
      ‖f s‖ ≤ bound * (2 + |s.im|) ^ (4 / 5 : ℝ)) :
    ‖triangularPartialSum coefficients N‖ ≤
      perronContourConstant * bound * (N : ℝ) ^ (left + 1) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hNscale : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from hN)
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have heq := normalizedVerticalIntegral_congr
    (fun s => LSeries coefficients s * perronKernel (N : ℝ) s)
    (fun s => f s * perronKernel (N : ℝ) s) 2
    (fun height => by rw [hidentification _ (by simp)])
  have hsum : triangularPartialSum coefficients N = (N : ℂ) *
      normalizedVerticalIntegral (fun s => f s * perronKernel (N : ℝ) s) 2 := by
    rw [← heq, perron_triangular_sum coefficients (sigma := (2 : ℝ)) hzero hN (by norm_num) hsummable]
    field_simp
  rw [hsum, perron_contour_shift hleft horder hNscale hbound hdifferentiable estimate,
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
