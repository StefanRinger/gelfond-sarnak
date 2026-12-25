module

public import GelfondSarnak.Differencing.FiniteLaw
public import GelfondSarnak.Fourier.ArcFourier

@[expose] public section

/-! Finite laws as actual probability measures, with no atom or endpoint removal. -/
set_option autoImplicit false
open MeasureTheory
open Classical
open scoped BigOperators ENNReal
namespace GelfondSarnak
noncomputable section

namespace FiniteLaw
variable {ι α : Type*} [Fintype ι] [MeasurableSpace α]

/-- The actual image distribution of a finite probability law. -/
def imageMeasure (p : FiniteLaw ι) (x : ι → α) : Measure α :=
  ∑ i, ENNReal.ofReal (p.weight i) • Measure.dirac (x i)

/-- The image distribution has total mass one, including repeated sample values. -/
instance imageMeasure_probability (p : FiniteLaw ι) (x : ι → α) :
    IsProbabilityMeasure (p.imageMeasure x) where
  measure_univ := by
    simp only [imageMeasure, Measure.finsetSum_apply, MeasurableSet.univ, Measure.smul_apply,
      Measure.dirac_apply_of_mem, Set.mem_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => p.nonneg i), p.total]
    simp

/-- Every measurable event is evaluated by the original finite weighted sum. -/
theorem imageMeasure_real (p : FiniteLaw ι) (x : ι → α) (s : Set α) (hs : MeasurableSet s) :
    (p.imageMeasure x).real s = p.real (fun i => if x i ∈ s then 1 else 0) := by
  classical
  rw [measureReal_def]
  simp only [imageMeasure, Measure.finsetSum_apply, hs, Measure.smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top (by simp) (by simp))]
  unfold real
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : x i ∈ s
  · simp [Measure.dirac_apply' _ hs, hi, ENNReal.toReal_ofReal (p.nonneg i)]
  · simp [Measure.dirac_apply' _ hs, hi]

/-- Integrating any complex function against this atomic distribution is exactly
its original finite expectation. -/
theorem imageMeasure_integral_complex [MeasurableSingletonClass α]
    (p : FiniteLaw ι) (x : ι → α) (f : α → ℂ) :
    (∫ y, f y ∂p.imageMeasure x) = p.complex (fun i => f (x i)) := by
  unfold imageMeasure
  rw [integral_finsetSum_measure]
  · simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (p.nonneg _),
      Complex.real_smul, complex]
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure (by simp)

/-- The Fourier moment under the image law is the original weighted Fourier sum. -/
theorem imageMeasure_fourier (p : FiniteLaw ι) (x : ι → UnitAddCircle) (n : ℤ) :
    Fourier.circleFourierMoment (p.imageMeasure x) n =
      p.complex (fun i => fourier n (x i)) :=
  p.imageMeasure_integral_complex x (fourier n)

end FiniteLaw

namespace Drawing

/-- Paper: b:sp-lowerdraw, a:fejer.
Finite-law Fourier bounds imply the same arc discrepancy, with atoms and
all endpoint conventions retained in the actual event. -/
theorem finiteLaw_arc_discrepancy {ι : Type*} [Fintype ι]
    (p : FiniteLaw ι) (x : ι → UnitAddCircle) {L : ℕ} (hL : 0 < L)
    (I : ArcSet) {B : ℝ} (hB : 0 ≤ B)
    (hmode : ∀ n : ℤ, n ≠ 0 → |n| < (L : ℤ) →
      ‖p.complex (fun i => fourier n (x i))‖ ≤ B) :
    |p.real (fun i => if x i ∈ I.carrier then 1 else 0) - I.length| ≤
      2 / Real.sqrt L + (L : ℝ) * B := by
  have h := Fourier.arc_discrepancy_le (p.imageMeasure x) hL I hB
    (fun n hn hnL => by rw [p.imageMeasure_fourier]; exact hmode n hn hnL)
  rwa [p.imageMeasure_real x I.carrier I.measurable] at h

/-- The original half-open arc convention is a direct instance. -/
theorem finiteLaw_circleArc_discrepancy {ι : Type*} [Fintype ι]
    (p : FiniteLaw ι) (x : ι → ℝ) {L : ℕ} (hL : 0 < L)
    (I : CircleArc) {B : ℝ} (hB : 0 ≤ B)
    (hmode : ∀ n : ℤ, n ≠ 0 → |n| < (L : ℤ) →
      ‖p.complex (fun i => fourier n ((x i : ℝ) : UnitAddCircle))‖ ≤ B) :
    |p.real (fun i => if I.contains (x i) then 1 else 0) - I.length| ≤
      2 / Real.sqrt L + (L : ℝ) * B := by
  have h := finiteLaw_arc_discrepancy p (fun i => (x i : UnitAddCircle)) hL I.asArcSet hB hmode
  simpa only [CircleArc.asArcSet, CircleArc.coe_mem_toSet_iff] using h

end Drawing
end
end GelfondSarnak
