import GelfondSarnak.Spectral.KernelTransfer
import GelfondSarnak.Spectral.FiniteFibreEquality
import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Logarithmic equality for the actual kernel transfer

The strict Jensen equality case is applied to translations by the finite
kernel. Translation invariance and preservation of Haar measure by the
endomorphism evaluate both logarithmic integrals. This removes the
inverse-branch data from the scalar pullback identity.

The normalized squared-modulus operator acts on the original continuous
functions. Failure of the strict logarithmic gap forces the pointwise
identity used in the exposed-frequency argument. Integrability of the
original logarithms and almost everywhere positivity remain explicit.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory
open scoped BigOperators Topology

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G]
  [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G]

/-- Paper: e:scalar. The original normalized squared-modulus
transfer operator on continuous functions, constructed from the actual
finite kernel and the actual multiplier. -/
def scalarKernelTransfer (A : G →+ G) [Fintype A.ker]
    (hA : Continuous A) (hsurj : Function.Surjective A)
    (growth : ℝ) (D : C(G, ℂ)) : C(G, ℝ) →L[ℝ] C(G, ℝ) :=
  growth⁻¹ • (kernelTransfer A hA hsurj).comp
    (ContinuousLinearMap.mul ℝ C(G, ℝ)
      ⟨fun x => ‖D x‖ ^ 2, D.continuous.norm.pow 2⟩)

variable [MeasurableSpace G] [BorelSpace G]

/-- Paper: e:scalar-equality. A reverse logarithmic inequality for
the actual continuous kernel transfer forces the original function to
be the pullback of its transfer. This uses no inverse-branch assumption. -/
theorem kernelTransfer_pullback_of_log_equality (A : G →+ G) [Fintype A.ker]
    (hA : Continuous A) (hsurj : Function.Surjective A)
    (μ : Measure G) [Measure.IsAddHaarMeasure μ] (f : C(G, ℝ))
    (hfpos : ∀ᵐ x ∂μ, 0 < f x)
    (hlogf : Integrable (fun x => Real.log (f x)) μ)
    (hlogP : Integrable (fun x => Real.log (kernelTransfer A hA hsurj f x)) μ)
    (hreverse : (∫ x, Real.log (kernelTransfer A hA hsurj f x) ∂μ) ≤
      ∫ x, Real.log (f x) ∂μ) :
    ∀ x, f x = kernelTransfer A hA hsurj f (A x) := by
  have hcard : (0 : ℝ) < Fintype.card A.ker := by
    exact_mod_cast Fintype.card_pos
  have hsum : (∑ _k : A.ker, (Fintype.card A.ker : ℝ)⁻¹) = 1 := by
    simp [hcard.ne']
  have hp : MeasurePreserving A μ μ := AddMonoidHom.measurePreserving hA hsurj rfl
  have htr (k : A.ker) : MeasurePreserving (fun x => x + (k : G)) μ μ :=
    measurePreserving_add_right μ (k : G)
  have hmean (x : G) :
      (∑ k : A.ker, (Fintype.card A.ker : ℝ)⁻¹ * f (x + (k : G))) =
        kernelTransfer A hA hsurj f (A x) := by
    rw [kernelTransfer_apply_image, Finset.mul_sum]
  have hmeanint :
      (∫ x, Real.log (∑ k : A.ker,
          (Fintype.card A.ker : ℝ)⁻¹ * f (x + (k : G))) ∂μ) =
        ∫ x, Real.log (kernelTransfer A hA hsurj f x) ∂μ := by
    simp_rw [hmean]
    have hm : AEStronglyMeasurable
        (fun x => Real.log (kernelTransfer A hA hsurj f x)) (Measure.map A μ) := by
      simpa only [hp.map_eq] using hlogP.aestronglyMeasurable
    simpa only [hp.map_eq] using (integral_map hp.measurable.aemeasurable hm).symm
  have heq := ae_eq_finite_mean_of_reverse_log_integral μ
    (fun _k : A.ker => (Fintype.card A.ker : ℝ)⁻¹)
    (fun _ => inv_pos.mpr hcard) hsum (fun k x => f (x + (k : G)))
    (fun k => (htr k).quasiMeasurePreserving.ae hfpos)
    (fun k => (htr k).integrable_comp_of_integrable hlogf)
    (by simpa only [hmean, Function.comp_def] using
      hp.integrable_comp_of_integrable hlogP) ?_
  · have hae : (fun x => f x) =ᵐ[μ]
        (fun x => kernelTransfer A hA hsurj f (A x)) := by
      filter_upwards [heq] with x hx
      simpa only [AddSubgroup.coe_zero, add_zero, hmean] using hx 0
    exact congrFun (Measure.eq_of_ae_eq hae f.continuous
      ((kernelTransfer A hA hsurj f).continuous.comp hA))
  · rw [hmeanint]
    have hlogtr (k : A.ker) : (∫ x, Real.log (f (x + (k : G))) ∂μ) =
        ∫ x, Real.log (f x) ∂μ :=
      integral_add_right_eq_self (fun x => Real.log (f x)) (k : G)
    simp_rw [hlogtr]
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hcard.ne', one_mul] using hreverse

/-- Paper: e:scalar-equality. For a fixed point of the actual
continuous squared-modulus kernel transfer, failure of the strict
logarithmic gap forces `|D|^2 h = growth * h o A` at every point.
The only analytic hypotheses left here concern the original logarithms
and their zero sets; the transfer and Jensen equality case are proved. -/
theorem scalarKernelTransfer_identity_of_no_log_gap (A : G →+ G) [Fintype A.ker]
    (hA : Continuous A) (hsurj : Function.Surjective A)
    (μ : Measure G) [Measure.IsAddHaarMeasure μ] [IsProbabilityMeasure μ]
    (D : C(G, ℂ)) (h : C(G, ℝ))
    (hD : ∀ᵐ x ∂μ, D x ≠ 0) (hh : ∀ᵐ x ∂μ, 0 < h x)
    (hlogD : Integrable (fun x => Real.log ‖D x‖) μ)
    (hlogh : Integrable (fun x => Real.log (h x)) μ)
    (growth : ℝ) (hgrowth : 0 < growth)
    (hfixed : scalarKernelTransfer A hA hsurj growth D h = h)
    (hnogap : Real.log growth ≤ 2 * ∫ x, Real.log ‖D x‖ ∂μ) :
    ∀ x, ‖D x‖ ^ 2 * h x = growth * h (A x) := by
  let f : C(G, ℝ) := ⟨fun x => ‖D x‖ ^ 2 * h x,
    (D.continuous.norm.pow 2).mul h.continuous⟩
  have hPf (x : G) : kernelTransfer A hA hsurj f x = growth * h x := by
    have he := congrArg (fun g : C(G, ℝ) => g x) hfixed
    change growth⁻¹ * kernelTransfer A hA hsurj f x = h x at he
    calc
      kernelTransfer A hA hsurj f x =
          growth * (growth⁻¹ * kernelTransfer A hA hsurj f x) := by
        rw [← mul_assoc, mul_inv_cancel₀ hgrowth.ne', one_mul]
      _ = growth * h x := by rw [he]
  have hfpos : ∀ᵐ x ∂μ, 0 < f x := by
    filter_upwards [hD, hh] with x hxD hxh
    exact mul_pos (pow_pos (norm_pos_iff.mpr hxD) 2) hxh
  have hfeq : (fun x => Real.log (f x)) =ᵐ[μ]
      (fun x => 2 * Real.log ‖D x‖ + Real.log (h x)) := by
    filter_upwards [hD, hh] with x hxD hxh
    change Real.log (‖D x‖ ^ 2 * h x) = _
    rw [Real.log_mul (pow_ne_zero 2 (norm_ne_zero_iff.mpr hxD)) (ne_of_gt hxh),
      Real.log_pow]
    norm_num
  have hpeq : (fun x => Real.log (kernelTransfer A hA hsurj f x)) =ᵐ[μ]
      (fun x => Real.log growth + Real.log (h x)) := by
    filter_upwards [hh] with x hxh
    rw [hPf]
    exact Real.log_mul hgrowth.ne' hxh.ne'
  have hlogf : Integrable (fun x => Real.log (f x)) μ :=
    ((hlogD.const_mul 2).add hlogh).congr hfeq.symm
  have hlogP : Integrable
      (fun x => Real.log (kernelTransfer A hA hsurj f x)) μ :=
    (integrable_const (Real.log growth) |>.add hlogh).congr hpeq.symm
  have hfmean : (∫ x, Real.log (f x) ∂μ) =
      2 * (∫ x, Real.log ‖D x‖ ∂μ) + ∫ x, Real.log (h x) ∂μ := by
    rw [integral_congr_ae hfeq,
      integral_add (hlogD.const_mul 2) hlogh, integral_const_mul]
  have hPmean : (∫ x, Real.log (kernelTransfer A hA hsurj f x) ∂μ) =
      Real.log growth + ∫ x, Real.log (h x) ∂μ := by
    rw [integral_congr_ae hpeq, integral_add (integrable_const _) hlogh]
    simp
  have hpull := kernelTransfer_pullback_of_log_equality A hA hsurj μ f
    hfpos hlogf hlogP (by rw [hfmean, hPmean]; exact add_le_add hnogap le_rfl)
  intro x
  exact (hpull x).trans (hPf (A x))

end GelfondSarnak.Spectral
