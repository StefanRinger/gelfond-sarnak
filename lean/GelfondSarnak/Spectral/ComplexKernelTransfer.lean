import GelfondSarnak.Spectral.KernelJensen

/-!
# The original kernel transfer on complex continuous functions

Real and imaginary parts extend the constructed real operator to the
space used by the finite Fourier-family compactness theorem. The same
finite-kernel formula, Haar integral and pullback identity hold exactly.
The resulting duality formula is the input for the actual transfer of
Fourier coefficients.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory
open scoped BigOperators Topology

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G]
  [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G]

/-- Paper: e:scalar. The canonical extension of the actual
finite-kernel transfer to complex continuous functions. It is continuous
and real linear by construction from real and imaginary parts. -/
def complexKernelTransfer (A : G →+ G) [Fintype A.ker]
    (hA : Continuous A) (hsurj : Function.Surjective A) :
    C(G, ℂ) →L[ℝ] C(G, ℂ) :=
  ((Complex.ofRealCLM.compLeftContinuous ℝ G).comp (kernelTransfer A hA hsurj)).comp
      (Complex.reCLM.compLeftContinuous ℝ G) +
    Complex.I •
      (((Complex.ofRealCLM.compLeftContinuous ℝ G).comp (kernelTransfer A hA hsurj)).comp
        (Complex.imCLM.compLeftContinuous ℝ G))

/-- Paper: e:scalar. Complex extension retains exactly the original
normalized finite-kernel formula, rather than defining another transfer. -/
theorem complexKernelTransfer_apply_image (A : G →+ G) [Fintype A.ker]
    (hA : Continuous A) (hsurj : Function.Surjective A)
    (f : C(G, ℂ)) (x : G) :
    complexKernelTransfer A hA hsurj f (A x) =
      (((Fintype.card A.ker : ℝ)⁻¹ : ℝ) : ℂ) * ∑ k : A.ker, f (x + (k : G)) := by
  change (kernelTransfer A hA hsurj (Complex.reCLM.compLeftContinuous ℝ G f) (A x) : ℂ) +
    Complex.I * (kernelTransfer A hA hsurj (Complex.imCLM.compLeftContinuous ℝ G f)
      (A x) : ℂ) = _
  rw [kernelTransfer_apply_image, kernelTransfer_apply_image]
  apply Complex.ext <;> simp [map_sum, Complex.mul_re, Complex.mul_im]

/-- Paper: e:scalar. The complex transfer agrees with the original
real transfer on every real-valued continuous function. -/
theorem complexKernelTransfer_ofReal (A : G →+ G) [Fintype A.ker]
    (hA : Continuous A) (hsurj : Function.Surjective A) (f : C(G, ℝ)) :
    complexKernelTransfer A hA hsurj (Complex.ofRealCLM.compLeftContinuous ℝ G f) =
      Complex.ofRealCLM.compLeftContinuous ℝ G (kernelTransfer A hA hsurj f) := by
  ext y
  obtain ⟨x, rfl⟩ := hsurj y
  rw [complexKernelTransfer_apply_image]
  change (((Fintype.card A.ker : ℝ)⁻¹ : ℝ) : ℂ) * ∑ k : A.ker, (f (x + (k : G)) : ℂ) =
    (kernelTransfer A hA hsurj f (A x) : ℂ)
  rw [kernelTransfer_apply_image]
  push_cast
  rfl

/-- Paper: e:scalar. Pullback factors pass through the actual
complex finite-kernel transfer on the original continuous functions. -/
theorem complexKernelTransfer_pullback (A : G →+ G) [Fintype A.ker]
    (hA : Continuous A) (hsurj : Function.Surjective A) (g h : C(G, ℂ)) :
    complexKernelTransfer A hA hsurj (g.comp ⟨A, hA⟩ * h) =
      g * complexKernelTransfer A hA hsurj h := by
  ext y
  obtain ⟨x, rfl⟩ := hsurj y
  simp only [ContinuousMap.mul_apply, complexKernelTransfer_apply_image,
    ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  have hk (k : A.ker) : A (x + (k : G)) = A x := by
    rw [map_add, k.property, add_zero]
  simp_rw [hk, ← Finset.mul_sum]
  ring

/-- Paper: e:scalar. The actual complex kernel transfer preserves
the original cone of real nonnegative functions. -/
theorem complexKernelTransfer_nonneg (A : G →+ G) [Fintype A.ker]
    (hA : Continuous A) (hsurj : Function.Surjective A) (f : C(G, ℂ))
    (hf : ∀ x, (f x).im = 0 ∧ 0 ≤ (f x).re) :
    ∀ x, (complexKernelTransfer A hA hsurj f x).im = 0 ∧
      0 ≤ (complexKernelTransfer A hA hsurj f x).re := by
  intro y
  obtain ⟨x, rfl⟩ := hsurj y
  rw [complexKernelTransfer_apply_image]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, mul_zero, sub_zero, zero_add, Complex.re_sum, Complex.im_sum]
  constructor
  · simp only [fun k : A.ker => (hf (x + (k : G))).1, Finset.sum_const_zero,
      mul_zero, add_zero]
  · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg (fun k _ => (hf _).2))

variable [MeasurableSpace G] [BorelSpace G]

/-- Paper: e:scalar. The actual complex finite-kernel transfer
preserves the original Haar integral, with no inverse-branch input. -/
theorem integral_complexKernelTransfer (A : G →+ G) [Fintype A.ker]
    (hA : Continuous A) (hsurj : Function.Surjective A)
    (μ : Measure G) [Measure.IsAddHaarMeasure μ] (f : C(G, ℂ)) :
    (∫ x, complexKernelTransfer A hA hsurj f x ∂μ) = ∫ x, f x ∂μ := by
  have hpres : MeasurePreserving A μ μ := AddMonoidHom.measurePreserving hA hsurj rfl
  have hm : AEStronglyMeasurable (complexKernelTransfer A hA hsurj f) (Measure.map A μ) := by
    simpa only [hpres.map_eq] using
      (complexKernelTransfer A hA hsurj f).continuous.aestronglyMeasurable
  have hi (k : A.ker) : Integrable (fun x => f (x + (k : G))) μ :=
    (f.continuous.comp (continuous_id.add continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hcard : (Fintype.card A.ker : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card A.ker).ne'
  calc
    (∫ x, complexKernelTransfer A hA hsurj f x ∂μ) =
        ∫ x, complexKernelTransfer A hA hsurj f (A x) ∂μ := by
      simpa only [hpres.map_eq] using integral_map hpres.measurable.aemeasurable hm
    _ = ∫ x, (((Fintype.card A.ker : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ k : A.ker, f (x + (k : G)) ∂μ := by
      simp_rw [complexKernelTransfer_apply_image]
    _ = (((Fintype.card A.ker : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ k : A.ker, ∫ x, f (x + (k : G)) ∂μ := by
      rw [integral_const_mul, integral_finsetSum Finset.univ (fun k _ => hi k)]
    _ = ∫ x, f x ∂μ := by
      simp_rw [integral_add_right_eq_self]
      simp [mul_assoc, hcard]

/-- Paper: e:scalar. Exact Haar duality identifies the original
complex transfer with pullback under the original endomorphism. This is
the coefficient identity needed for the actual Fourier-frequency transfer. -/
theorem complexKernelTransfer_integral_duality (A : G →+ G) [Fintype A.ker]
    (hA : Continuous A) (hsurj : Function.Surjective A)
    (μ : Measure G) [Measure.IsAddHaarMeasure μ] (f g : C(G, ℂ)) :
    (∫ x, g x * complexKernelTransfer A hA hsurj f x ∂μ) =
      ∫ x, g (A x) * f x ∂μ := by
  have he := integral_complexKernelTransfer A hA hsurj μ (g.comp ⟨A, hA⟩ * f)
  rw [complexKernelTransfer_pullback] at he
  exact he

end GelfondSarnak.Spectral
