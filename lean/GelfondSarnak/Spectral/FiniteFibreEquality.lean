import GelfondSarnak.Spectral.Statements
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
import GelfondSarnak.Spectral.ScalarMass
import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Equality in the finite-fibre logarithmic inequality

Integrating the strict concavity inequality forces equality on almost
every finite fibre when the integral inequality goes in the opposite
direction. A full-support measure and continuity then give the identity
at every original point. The finite inverse-fibre averaging data are an
explicit open construction input listed in `Spectral.ProofInputs`.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory
open scoped BigOperators

/-- Paper: e:scalar-equality. A reverse integrated logarithmic Jensen
inequality for a finite positive average forces every fibre value to
equal its actual mean almost everywhere. -/
theorem ae_eq_finite_mean_of_reverse_log_integral {ι X : Type*}
    [Fintype ι] [MeasurableSpace X] (μ : Measure X)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (f : ι → X → ℝ)
    (hpos : ∀ i, ∀ᵐ x ∂μ, 0 < f i x)
    (hlog : ∀ i, Integrable (fun x => Real.log (f i x)) μ)
    (hlogmean : Integrable (fun x => Real.log (∑ i, w i * f i x)) μ)
    (hreverse : (∫ x, Real.log (∑ i, w i * f i x) ∂μ) ≤
      ∑ i, w i * ∫ x, Real.log (f i x) ∂μ) :
    ∀ᵐ x ∂μ, ∀ i, f i x = ∑ j, w j * f j x := by
  classical
  have hint : Integrable (fun x => ∑ i, w i * Real.log (f i x)) μ :=
    integrable_finsetSum Finset.univ (fun i _ => (hlog i).const_mul (w i))
  have hJ : (fun x => ∑ i, w i * Real.log (f i x)) ≤ᵐ[μ]
      (fun x => Real.log (∑ i, w i * f i x)) := by
    filter_upwards [ae_all_iff.mpr hpos] with x hx
    simpa only [smul_eq_mul] using strictConcaveOn_log_Ioi.concaveOn.le_map_sum
      (t := Finset.univ) (p := fun i => f i x)
      (fun i _ => (hw i).le) hsum (fun i _ => hx i)
  have hreverse' : (∫ x, Real.log (∑ i, w i * f i x) ∂μ) ≤
      ∫ x, ∑ i, w i * Real.log (f i x) ∂μ := by
    rw [integral_finsetSum Finset.univ (fun i _ => (hlog i).const_mul (w i))]
    simp only [integral_const_mul]
    exact hreverse
  have heq : (fun x => ∑ i, w i * Real.log (f i x)) =ᵐ[μ]
      (fun x => Real.log (∑ i, w i * f i x)) :=
    (integral_eq_iff_of_ae_le hint hlogmean hJ).mp
      (le_antisymm (integral_mono_ae hint hlogmean hJ) hreverse')
  filter_upwards [ae_all_iff.mpr hpos, heq] with x hx heq
  have hpoint : Real.log (∑ i, w i • f i x) =
      ∑ i, w i • Real.log (f i x) := by
    simpa only [smul_eq_mul] using heq.symm
  have he := (strictConcaveOn_log_Ioi.map_sum_eq_iff
    (t := Finset.univ) (w := w) (p := fun i => f i x)
    (fun i _ => hw i) hsum (fun i _ => hx i)).mp hpoint
  intro i
  simpa only [smul_eq_mul] using he i (Finset.mem_univ i)

end GelfondSarnak.Spectral
