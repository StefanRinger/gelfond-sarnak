import GelfondSarnak.GRH.PerronRectangle
import GelfondSarnak.GRH.PerronDecay

/-!
# Passage from finite rectangles to full vertical lines

Integrability on the vertical sides and vanishing horizontal sides are
proved separately from the finite Cauchy identity. The resulting
contour transfer has no residue assumption; the principal part is
separated before applying it.
-/

set_option autoImplicit false

open Complex MeasureTheory Filter Set
open scoped Topology

namespace GelfondSarnak.GRH

noncomputable section

/-- Paper: a:grh-progression. Integrable vertical segments converge
to the full oriented vertical line integral. -/
theorem verticalSegmentIntegral_tendsto (f : ℂ → ℂ) (sigma : ℝ)
    (hintegrable : Integrable (fun height : ℝ =>
      f ((sigma : ℂ) + (height : ℂ) * Complex.I))) :
    Tendsto (fun height : ℝ => verticalSegmentIntegral f sigma (-height) height)
      atTop (𝓝 (verticalIntegral f sigma)) := by
  have h := (intervalIntegral_tendsto_integral hintegrable
    tendsto_neg_atTop_atBot tendsto_id).const_mul Complex.I
  simpa only [verticalSegmentIntegral, verticalIntegral, id] using h

/-- Paper: a:grh-progression. A full vertical contour shift follows
from Cauchy--Goursat, integrable sides, and actual vanishing horizontal integrals. -/
theorem normalizedVerticalIntegral_eq_of_vanishing_sides (f : ℂ → ℂ) (left right : ℝ)
    (hdifferentiable : ∀ height : ℝ,
      DifferentiableOn ℂ f (closedRectangle ((left : ℂ) - Complex.I * (height : ℂ))
        ((right : ℂ) + Complex.I * (height : ℂ))))
    (hleft : Integrable (fun height : ℝ => f ((left : ℂ) + (height : ℂ) * Complex.I)))
    (hright : Integrable (fun height : ℝ => f ((right : ℂ) + (height : ℂ) * Complex.I)))
    (htop : Tendsto (fun height : ℝ => horizontalSegmentIntegral f left right height)
      atTop (𝓝 0))
    (hbottom : Tendsto (fun height : ℝ => horizontalSegmentIntegral f left right (-height))
      atTop (𝓝 0)) :
    normalizedVerticalIntegral f right = normalizedVerticalIntegral f left := by
  have hleftlimit := verticalSegmentIntegral_tendsto f left hleft
  have hrightlimit := verticalSegmentIntegral_tendsto f right hright
  have hexpression := (hleftlimit.add htop).sub hbottom
  simp only [add_zero, sub_zero] at hexpression
  have hsecond : Tendsto (fun height : ℝ =>
      verticalSegmentIntegral f right (-height) height) atTop (𝓝 (verticalIntegral f left)) := by
    convert hexpression using 1
    funext height
    exact rectangle_shift (hdifferentiable height)
  have heq : verticalIntegral f right = verticalIntegral f left :=
    tendsto_nhds_unique hrightlimit hsecond
  exact congrArg (fun value : ℂ => (1 / (2 * (Real.pi : ℂ) * Complex.I)) * value) heq

/-- Paper: a:grh-progression. Multiplying sublinear vertical growth by
the actual Perron kernel yields the universal integrable majorant. -/
theorem norm_perron_product_le {f : ℂ → ℂ} {scale sigma bound : ℝ}
    (hscale : 0 < scale) (hsigma : 1 / 2 ≤ sigma) (hbound : 0 ≤ bound)
    (estimate : ∀ height : ℝ, ‖f ((sigma : ℂ) + (height : ℂ) * Complex.I)‖ ≤
      bound * (2 + |height|) ^ (4 / 5 : ℝ)) (height : ℝ) :
    ‖f ((sigma : ℂ) + (height : ℂ) * Complex.I) *
      perronKernel scale ((sigma : ℂ) + (height : ℂ) * Complex.I)‖ ≤
        (4 * bound * scale ^ sigma) * perronHeightMajorant height := by
  rw [norm_mul]
  calc
    _ ≤ (bound * (2 + |height|) ^ (4 / 5 : ℝ)) *
        (4 * scale ^ sigma / (1 + height ^ 2)) :=
      mul_le_mul (estimate height) (perron_kernel_vertical hscale hsigma height)
        (norm_nonneg _) (by positivity)
    _ = _ := by unfold perronHeightMajorant; ring

/-- Paper: a:grh-progression. The entire shifted integrand is
absolutely integrable under the established sublinear growth bound. -/
theorem integrable_perron_product {f : ℂ → ℂ} {scale sigma bound : ℝ}
    (hscale : 0 < scale) (hsigma : 1 / 2 ≤ sigma) (hbound : 0 ≤ bound)
    (hcontinuous : Continuous (fun height : ℝ =>
      f ((sigma : ℂ) + (height : ℂ) * Complex.I)))
    (estimate : ∀ height : ℝ, ‖f ((sigma : ℂ) + (height : ℂ) * Complex.I)‖ ≤
      bound * (2 + |height|) ^ (4 / 5 : ℝ)) :
    Integrable (fun height : ℝ => f ((sigma : ℂ) + (height : ℂ) * Complex.I) *
      perronKernel scale ((sigma : ℂ) + (height : ℂ) * Complex.I)) := by
  apply (integrable_perronHeightMajorant.const_mul (4 * bound * scale ^ sigma)).mono'
    (hcontinuous.aestronglyMeasurable.mul (perronKernel_integrable hscale hsigma).aestronglyMeasurable)
  exact Filter.Eventually.of_forall (norm_perron_product_le hscale hsigma hbound estimate)

/-- Paper: a:grh-progression. The shifted vertical integral retains
exactly the expected factor `scale^sigma`. -/
theorem norm_vertical_perron_product_le {f : ℂ → ℂ} {scale sigma bound : ℝ}
    (hscale : 0 < scale) (hsigma : 1 / 2 ≤ sigma) (hbound : 0 ≤ bound)
    (estimate : ∀ height : ℝ, ‖f ((sigma : ℂ) + (height : ℂ) * Complex.I)‖ ≤
      bound * (2 + |height|) ^ (4 / 5 : ℝ)) :
    ‖verticalIntegral (fun s => f s * perronKernel scale s) sigma‖ ≤
      (4 * bound * scale ^ sigma) * perronHeightIntegral := by
  rw [verticalIntegral, norm_mul, Complex.norm_I, one_mul]
  have h := norm_integral_le_of_norm_le
    (integrable_perronHeightMajorant.const_mul (4 * bound * scale ^ sigma))
    (Filter.Eventually.of_forall (norm_perron_product_le hscale hsigma hbound estimate))
  simpa only [integral_const_mul, perronHeightIntegral] using h

/-- Paper: a:grh-progression. Every horizontal side has its explicit
height-decay factor, uniformly across the entire real strip. -/
theorem norm_horizontal_perron_product_le {f : ℂ → ℂ}
    {scale left right bound height : ℝ} (hscale : 1 ≤ scale) (horder : left ≤ right)
    (hbound : 0 ≤ bound) (hheight : height ≠ 0)
    (estimate : ∀ sigma ∈ Icc left right,
      ‖f ((sigma : ℂ) + (height : ℂ) * Complex.I)‖ ≤
        bound * (2 + |height|) ^ (4 / 5 : ℝ)) :
    ‖horizontalSegmentIntegral (fun s => f s * perronKernel scale s) left right height‖ ≤
      (bound * scale ^ right * (right - left)) *
        ((2 + |height|) ^ (4 / 5 : ℝ) / height ^ 2) := by
  have hscalepositive : 0 < scale := zero_lt_one.trans_le hscale
  have hpoint : ∀ sigma ∈ Set.uIoc left right,
      ‖f ((sigma : ℂ) + (height : ℂ) * Complex.I) *
        perronKernel scale ((sigma : ℂ) + (height : ℂ) * Complex.I)‖ ≤
        bound * scale ^ right * ((2 + |height|) ^ (4 / 5 : ℝ) / height ^ 2) := by
    intro sigma hsigma
    have hsigma' : sigma ∈ Icc left right :=
      Ioc_subset_Icc_self (by simpa only [uIoc_of_le horder] using hsigma)
    have hpower : scale ^ sigma ≤ scale ^ right :=
      Real.rpow_le_rpow_of_exponent_le hscale hsigma'.2
    rw [norm_mul]
    calc
      _ ≤ (bound * (2 + |height|) ^ (4 / 5 : ℝ)) * (scale ^ sigma / height ^ 2) :=
        mul_le_mul (estimate sigma hsigma')
          (perron_kernel_horizontal hscalepositive sigma hheight) (norm_nonneg _) (by positivity)
      _ ≤ (bound * (2 + |height|) ^ (4 / 5 : ℝ)) * (scale ^ right / height ^ 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpower (sq_nonneg _))
          (by positivity)
      _ = _ := by ring
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
  simp only [abs_of_nonneg (sub_nonneg.mpr horder)] at h
  exact h.trans_eq (by ring)

/-- Paper: a:grh-progression. The two actual horizontal integrals
vanish under the proved sublinear strip growth, so no contour boundary
term is left as an assumption. -/
theorem horizontal_perron_products_tendsto_zero {f : ℂ → ℂ}
    {scale left right bound : ℝ} (hscale : 1 ≤ scale) (horder : left ≤ right)
    (hbound : 0 ≤ bound)
    (estimate : ∀ sigma ∈ Icc left right, ∀ height : ℝ,
      ‖f ((sigma : ℂ) + (height : ℂ) * Complex.I)‖ ≤
        bound * (2 + |height|) ^ (4 / 5 : ℝ)) :
    Tendsto (fun height : ℝ =>
      horizontalSegmentIntegral (fun s => f s * perronKernel scale s) left right height)
      atTop (𝓝 0) ∧
    Tendsto (fun height : ℝ =>
      horizontalSegmentIntegral (fun s => f s * perronKernel scale s) left right (-height))
      atTop (𝓝 0) := by
  have hlimit : Tendsto (fun height : ℝ =>
      (bound * scale ^ right * (right - left)) *
        ((2 + |height|) ^ (4 / 5 : ℝ) / height ^ 2)) atTop (𝓝 0) := by
    simpa using perron_horizontal_height_tendsto_zero.const_mul
      (bound * scale ^ right * (right - left))
  constructor
  · apply squeeze_zero_norm' _ hlimit
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with height hheight
    exact norm_horizontal_perron_product_le hscale horder hbound (by linarith)
      (fun sigma hsigma => estimate sigma hsigma height)
  · apply squeeze_zero_norm' _ hlimit
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with height hheight
    have h := norm_horizontal_perron_product_le hscale horder hbound
      (show -height ≠ 0 by linarith) (fun sigma hsigma => estimate sigma hsigma (-height))
    simpa only [abs_neg, neg_sq] using h

end

end GelfondSarnak.GRH
