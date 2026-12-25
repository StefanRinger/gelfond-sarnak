module

public import GelfondSarnak.Carry.Moments
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

/-!
# Transfer from original offset marginals

The event is kept inside every fiber of the original random residue.
No conditioning on other offsets, and no independence of different
offsets, occurs in these results.
-/

noncomputable section

namespace GelfondSarnak

open Classical MeasureTheory
open scoped BigOperators

/-- Paper: `b:lem-randomoffsets`, a bound on original residue fibers inside the event. -/
def OriginalMarginalBound {Ω : Type*} [MeasurableSpace Ω] {Q : ℕ}
    (μ : Measure Ω) (E : Set Ω) (D : Ω → Fin Q) (C : ℝ) : Prop :=
  ∀ d : Fin Q, μ.real (E ∩ D ⁻¹' {d}) ≤ C / (Q : ℝ)

theorem finite_marginal_indicator_sum {Ω ι : Type*} [Fintype ι]
    (D : Ω → ι) (F : ι → ℝ) (x : Ω) :
    (∑ d : ι, (D ⁻¹' {d}).indicator (fun _ => F d) x) = F (D x) := by
  simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff]
  simp

/-- Paper: `b:lem-randomoffsets`, every function of a finite measurable residue is integrable. -/
theorem integrable_finite_marginal {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (μ : Measure Ω) [IsFiniteMeasure μ] (D : Ω → ι) (hD : Measurable D) (F : ι → ℝ) :
    Integrable (fun x => F (D x)) μ := by
  have hterm (d : ι) : Integrable ((D ⁻¹' {d}).indicator (fun _ => F d)) μ :=
    (integrable_const (F d)).indicator (hD (measurableSet_singleton d))
  have hsum := integrable_finsetSum Finset.univ (fun d _ => hterm d)
  simpa only [finite_marginal_indicator_sum] using hsum

/-- Paper: `b:lem-randomoffsets`, the exact integral over the original residue fibers. -/
theorem integral_finite_marginal {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (μ : Measure Ω) [IsFiniteMeasure μ] (D : Ω → ι) (hD : Measurable D) (F : ι → ℝ) :
    (∫ x, F (D x) ∂μ) = ∑ d : ι, μ.real (D ⁻¹' {d}) * F d := by
  have hterm (d : ι) : Integrable ((D ⁻¹' {d}).indicator (fun _ => F d)) μ :=
    (integrable_const (F d)).indicator (hD (measurableSet_singleton d))
  calc
    (∫ x, F (D x) ∂μ) =
        ∫ x, ∑ d : ι, (D ⁻¹' {d}).indicator (fun _ => F d) x ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => (finite_marginal_indicator_sum D F x).symm
    _ = ∑ d : ι, ∫ x, (D ⁻¹' {d}).indicator (fun _ => F d) x ∂μ :=
      integral_finsetSum _ (fun d _ => hterm d)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d _
      rw [integral_indicator_const _ (hD (measurableSet_singleton d)), smul_eq_mul]

/-- Paper: `b:lem-randomoffsets`, restriction preserves the event in each original fiber. -/
theorem setIntegral_finite_marginal {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (μ : Measure Ω) [IsFiniteMeasure μ] (E : Set Ω)
    (D : Ω → ι) (hD : Measurable D) (F : ι → ℝ) :
    (∫ x in E, F (D x) ∂μ) = ∑ d : ι, μ.real (E ∩ D ⁻¹' {d}) * F d := by
  rw [integral_finite_marginal (μ.restrict E) D hD F]
  apply Finset.sum_congr rfl
  intro d _
  rw [measureReal_restrict_apply (hD (measurableSet_singleton d)), Set.inter_comm]

/-- Paper: `b:lem-randomoffsets`, a nonnegative test transfers using only its own original marginal.
-/
theorem integral_original_marginal_le {Ω : Type*} [MeasurableSpace Ω] {Q : ℕ}
    (μ : Measure Ω) [IsFiniteMeasure μ] (E : Set Ω)
    (D : Ω → Fin Q) (hD : Measurable D) (C : ℝ)
    (hbound : OriginalMarginalBound μ E D C) (F : Fin Q → ℝ) (hF : ∀ d, 0 ≤ F d) :
    (∫ x in E, F (D x) ∂μ) ≤ C * ((∑ d : Fin Q, F d) / (Q : ℝ)) := by
  rw [setIntegral_finite_marginal μ E D hD F]
  calc
    (∑ d : Fin Q, μ.real (E ∩ D ⁻¹' {d}) * F d) ≤
        ∑ d : Fin Q, (C / (Q : ℝ)) * F d :=
      Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_right (hbound d) (hF d)
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- Paper: `b:lem-randomoffsets`, the exponential moment under an arbitrary original joint law. -/
theorem original_marginal_blockFailure_moment_le {Ω : Type*} [MeasurableSpace Ω]
    {Q R m s : ℕ} (μ : Measure Ω) [IsFiniteMeasure μ] (E : Set Ω)
    (D : Ω → Fin Q) (hD : Measurable D) (C : ℝ) (hC : 0 ≤ C)
    (hbound : OriginalMarginalBound μ E D C)
    (hR : 0 < R) (hQ : 0 < Q) (hdiv : R ^ m ∣ Q) (hs : 0 < s)
    (B : Finset (Fin R)) (g : ℝ) (hg : 0 ≤ g) (hsg : (s : ℝ) * g ≤ 1)
    (hbad : (B.card : ℝ) / (R : ℝ) ≤ 1 / (8 * (s : ℝ))) :
    (∫ x in E, Real.exp ((s : ℝ) * g / 2 *
      blockFailureCount B (radixPrefix hR m (D x))) ∂μ) ≤
      C * Real.exp (g * (m : ℝ) / 8) := by
  exact (integral_original_marginal_le μ E D hD C hbound
    (fun d => Real.exp ((s : ℝ) * g / 2 * blockFailureCount B (radixPrefix hR m d)))
    (fun _ => (Real.exp_pos _).le)).trans
      (mul_le_mul_of_nonneg_left
        (uniform_blockFailure_moment_le hR hQ hdiv hs B g hg hsg hbad) hC)

end GelfondSarnak
