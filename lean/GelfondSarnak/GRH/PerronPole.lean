import GelfondSarnak.GRH.PerronInversion

/-!
# The explicit principal-pole contribution

The Mellin transform of `(max (1-u) 0)^2 / (2u)` is
`1 / ((s-1) s (s+1))` for `Re s > 1`. Mellin inversion therefore
computes the pole contribution without assuming a residue formula.
-/

set_option autoImplicit false

open Complex Set MeasureTheory
open scoped Classical

namespace GelfondSarnak.GRH

noncomputable section

/-- The inverse Mellin profile of the simple pole times the triangular kernel. -/
def poleTriangleWeight (u : ℝ) : ℂ :=
  (((max (1 - u) 0) ^ 2 / (2 * u) : ℝ) : ℂ)

/-- Paper: a:grh-progression. The principal part has an explicit Mellin
transform on the half-plane of absolute convergence. -/
theorem poleTriangleWeight_hasMellin {s : ℂ} (hs : 1 < s.re) :
    HasMellin poleTriangleWeight s (1 / ((s - 1) * s * (s + 1))) := by
  have hm := hasMellin_cpow_Ioc (-1 : ℂ) (s := s) (by simpa using sub_pos.mpr hs)
  have hz := hasMellin_one_Ioc (zero_lt_one.trans hs)
  have hp := hasMellin_cpow_Ioc (1 : ℂ) (s := s) (by
    simp only [Complex.one_re]
    linarith)
  have hmh := hasMellin_const_smul hm.1 (1 / 2 : ℂ)
  have hph := hasMellin_const_smul hp.1 (1 / 2 : ℂ)
  have hsub := hasMellin_sub hmh.1 hz.1
  have hadd := hasMellin_add hsub.1 hph.1
  rw [hsub.2, hmh.2, hz.2, hph.2, hm.2, hp.2] at hadd
  simp only [smul_eq_mul] at hadd
  let profile : ℝ → ℂ := fun u =>
    (1 / 2 : ℂ) * (Ioc (0 : ℝ) 1).indicator (fun v => (v : ℂ) ^ (-1 : ℂ)) u -
      (Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) u +
      (1 / 2 : ℂ) * (Ioc (0 : ℝ) 1).indicator (fun v => (v : ℂ) ^ (1 : ℂ)) u
  have heq : ∀ u ∈ Ioi (0 : ℝ), poleTriangleWeight u = profile u := by
    intro u hu
    by_cases huone : u ≤ 1
    · have hmem : u ∈ Ioc (0 : ℝ) 1 := ⟨hu, huone⟩
      have hune : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
      simp only [poleTriangleWeight, profile, indicator_of_mem hmem,
        max_eq_left (sub_nonneg.mpr huone), Complex.cpow_neg_one, Complex.cpow_one]
      push_cast
      field_simp <;> ring
    · have hmem : u ∉ Ioc (0 : ℝ) 1 := fun h => huone h.2
      simp [poleTriangleWeight, profile, indicator_of_notMem hmem,
        max_eq_right (by linarith : 1 - u ≤ 0)]
  have hconvergent : MellinConvergent poleTriangleWeight s := by
    exact hadd.1.congr_fun (fun u hu => by rw [heq u hu]) measurableSet_Ioi
  refine ⟨hconvergent, ?_⟩
  calc
    mellin poleTriangleWeight s = mellin profile s := by
      unfold mellin
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      dsimp only
      rw [heq u hu]
    _ = (1 / 2 : ℂ) * (1 / (s + -1)) - 1 / s +
        (1 / 2 : ℂ) * (1 / (s + 1)) := hadd.2
    _ = _ := by
      have hs0 : s ≠ 0 := by intro h; norm_num [h] at hs
      have hs1 : s ≠ 1 := by intro h; norm_num [h] at hs
      have hsneg : s + 1 ≠ 0 := by
        intro h
        have hre := congrArg Complex.re h
        simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
        linarith
      rw [show s + -1 = s - 1 by ring]
      field_simp [hs0, sub_ne_zero.mpr hs1, hsneg] <;> ring

/-- Paper: a:grh-progression. The pole profile is continuous at every
positive Mellin-inversion point. -/
theorem continuousAt_poleTriangleWeight {u : ℝ} (hu : 0 < u) :
    ContinuousAt poleTriangleWeight u := by
  unfold poleTriangleWeight
  fun_prop (disch := positivity)

/-- Paper: a:grh-progression. The explicit principal-part Mellin
transform is absolutely integrable on every vertical line of real part at least two. -/
theorem poleTriangleWeight_verticalIntegrable {sigma : ℝ} (hsigma : 2 ≤ sigma) :
    Complex.VerticalIntegrable (mellin poleTriangleWeight) sigma := by
  have hsigmapositive : (1 / 2 : ℝ) ≤ sigma := by linarith
  have hkernel := perronKernel_integrable (by norm_num : (0 : ℝ) < 1) hsigmapositive
  have hnorm : ∀ height : ℝ,
      (1 : ℝ) ≤ ‖((sigma : ℂ) + (height : ℂ) * Complex.I) - 1‖ := by
    intro height
    have h := Complex.abs_re_le_norm (((sigma : ℂ) + (height : ℂ) * Complex.I) - 1)
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_self,
      add_zero, Complex.one_re] at h
    rw [abs_of_pos (by linarith : 0 < sigma - 1)] at h
    linarith
  have hnonzero : ∀ height : ℝ,
      ((sigma : ℂ) + (height : ℂ) * Complex.I) - 1 ≠ 0 := by
    intro height hzero
    have h := hnorm height
    norm_num [hzero] at h
  have heq : (fun height : ℝ =>
      mellin poleTriangleWeight ((sigma : ℂ) + (height : ℂ) * Complex.I)) =
      (fun height : ℝ => ((((sigma : ℂ) + (height : ℂ) * Complex.I) - 1)⁻¹) *
        perronKernel 1 ((sigma : ℂ) + (height : ℂ) * Complex.I)) := by
    funext height
    rw [(poleTriangleWeight_hasMellin (by simpa using (show 1 < sigma by linarith))).2]
    simp only [perronKernel, Complex.ofReal_one, Complex.one_cpow,
      div_eq_mul_inv, mul_inv_rev, one_mul] <;> ring
  change Integrable (fun height : ℝ =>
    mellin poleTriangleWeight ((sigma : ℂ) + (height : ℂ) * Complex.I))
  rw [heq]
  have hcontinuous : Continuous (fun height : ℝ =>
      ((((sigma : ℂ) + (height : ℂ) * Complex.I) - 1)⁻¹)) := by
    apply Continuous.inv₀ _ hnonzero
    fun_prop
  apply hkernel.norm.mono'
    (hcontinuous.aestronglyMeasurable.mul hkernel.aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro height
  simp only [Pi.mul_apply]
  rw [norm_mul, norm_inv]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (hnorm height))

/-- Paper: a:grh-progression. Multiplying the triangular kernel by
its principal pole is absolutely integrable on the initial vertical line. -/
theorem perron_pole_integrable {scale sigma : ℝ} (hscale : 0 < scale)
    (hsigma : 2 ≤ sigma) :
    Integrable (fun height : ℝ =>
      perronKernel scale ((sigma : ℂ) + (height : ℂ) * Complex.I) /
        (((sigma : ℂ) + (height : ℂ) * Complex.I) - 1)) := by
  have hkernel := perronKernel_integrable hscale (by linarith : 1 / 2 ≤ sigma)
  have hnorm (height : ℝ) :
      1 ≤ ‖((sigma : ℂ) + (height : ℂ) * Complex.I) - 1‖ := by
    have h := Complex.re_le_norm (((sigma : ℂ) + (height : ℂ) * Complex.I) - 1)
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_self,
      add_zero, Complex.one_re] at h
    linarith
  have hnonzero (height : ℝ) :
      ((sigma : ℂ) + (height : ℂ) * Complex.I) - 1 ≠ 0 := by
    intro hzero
    have h := hnorm height
    norm_num [hzero] at h
  have hcontinuous : Continuous (fun height : ℝ =>
      ((((sigma : ℂ) + (height : ℂ) * Complex.I) - 1)⁻¹)) := by
    apply Continuous.inv₀ _ hnonzero
    fun_prop
  apply hkernel.norm.mono'
    (by simpa only [div_eq_mul_inv, Pi.mul_def] using
      hkernel.aestronglyMeasurable.mul hcontinuous.aestronglyMeasurable)
  exact Filter.Eventually.of_forall (fun height => by
    rw [norm_div]
    exact div_le_self (norm_nonneg _) (hnorm height))

/-- Paper: a:grh-progression. Mellin inversion computes the simple-pole
contribution to the triangular Perron integral exactly. -/
theorem perron_pole_inversion {scale sigma : ℝ} (hscale : 0 < scale) (hsigma : 2 ≤ sigma) :
    normalizedVerticalIntegral (fun s => perronKernel scale s / (s - 1)) sigma =
      poleTriangleWeight (1 / scale) := by
  have hsone : 1 < sigma := by linarith
  have hi := mellinInv_mellin_eq sigma poleTriangleWeight (one_div_pos.mpr hscale)
    (poleTriangleWeight_hasMellin (by simpa using hsone)).1
    (poleTriangleWeight_verticalIntegrable hsigma)
    (continuousAt_poleTriangleWeight (one_div_pos.mpr hscale))
  have hpoint : ∀ height : ℝ,
      ((1 / scale : ℝ) : ℂ) ^ (-((sigma : ℂ) + (height : ℂ) * Complex.I)) *
        mellin poleTriangleWeight ((sigma : ℂ) + (height : ℂ) * Complex.I) =
          perronKernel scale ((sigma : ℂ) + (height : ℂ) * Complex.I) /
            (((sigma : ℂ) + (height : ℂ) * Complex.I) - 1) := by
    intro height
    rw [show (1 / scale : ℝ) = scale⁻¹ by ring, Complex.ofReal_inv,
      Complex.inv_cpow_ofReal_nonneg hscale.le, Complex.cpow_neg, inv_inv,
      (poleTriangleWeight_hasMellin (by simpa using hsone)).2]
    unfold perronKernel
    simp only [div_eq_mul_inv, mul_inv_rev, one_mul] <;> ring
  have hconstant : (1 / (2 * (Real.pi : ℂ) * Complex.I)) * Complex.I =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) := by
    push_cast
    field_simp
  rw [← hi]
  simp only [normalizedVerticalIntegral, verticalIntegral, mellinInv,
    smul_eq_mul, ← mul_assoc, hconstant]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun height => (hpoint height).symm

/-- Paper: a:grh-progression. The principal-pole term has the exact
quadratic primitive required for finite unsmoothing. -/
theorem perron_pole_value {scale sigma : ℝ} (hscale : 1 ≤ scale) (hsigma : 2 ≤ sigma) :
    normalizedVerticalIntegral (fun s => perronKernel scale s / (s - 1)) sigma =
      (scale : ℂ) / 2 - 1 + 1 / (2 * (scale : ℂ)) := by
  have hpositive : 0 < scale := zero_lt_one.trans_le hscale
  have hnonzero : (scale : ℂ) ≠ 0 := by exact_mod_cast hpositive.ne'
  rw [perron_pole_inversion hpositive hsigma, poleTriangleWeight,
    max_eq_left (sub_nonneg.mpr ((div_le_one hpositive).mpr hscale))]
  push_cast
  field_simp <;> ring

end

end GelfondSarnak.GRH
