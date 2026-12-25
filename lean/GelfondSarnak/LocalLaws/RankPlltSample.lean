import GelfondSarnak.LocalLaws.RankPlltChar
import GelfondSarnak.PisotResidues.RankCongruence

/-!
# The sample measure and the model measure

The probability `Pr_X` of `cllt:pllt` as a measure on `ℕ` (`plawMeasure`):
`ν = ∑_{1 ≤ n ≤ X} (h(n)/B(X)) δ_n`, `h = 1` or `h = 1_prime`, `B(X) = ⌊X⌋` or `π(X)`. It is a
probability measure for `X ≥ 2`, its integrals are the sample means `plawExpect`, and
`ν(S = k)`, `ν(S ≡ r)` are the probabilities `plawProb`. The model measure is the normalized
Lebesgue measure on `[0, β^h)` (`modelMeasure`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset GelfondSarnak.Pisot GelfondSarnak.PisotNumeration GelfondSarnak.Targets MeasureTheory

/-- The sample measure `Pr_X` on `ℕ`. -/
def plawMeasure (ps : Bool) (X : ℝ) : Measure ℕ :=
  ∑ n ∈ Icc 1 ⌊X⌋₊,
    ENNReal.ofReal ((mainSamplingWeight ps).value n / (mainBaseline ⌊X⌋₊ ps : ℝ)) •
      Measure.dirac n

theorem weight_nonneg (ps : Bool) (n : ℕ) : 0 ≤ (mainSamplingWeight ps).value n := by
  cases ps <;> simp only [mainSamplingWeight, Bool.false_eq_true, if_false, if_true,
    ArithmeticWeight.value] <;> split_ifs <;> norm_num

theorem weight_le_one (ps : Bool) (n : ℕ) : (mainSamplingWeight ps).value n ≤ 1 := by
  cases ps <;> simp only [mainSamplingWeight, Bool.false_eq_true, if_false, if_true,
    ArithmeticWeight.value] <;> split_ifs <;> norm_num

theorem baseline_pos (ps : Bool) {X : ℝ} (hX : 2 ≤ X) : 0 < (mainBaseline ⌊X⌋₊ ps : ℝ) := by
  have hb := PisotResidues.rc_baseline_lower ps hX
  have hlow : 0 < Real.log 2 / 6 * X / Real.log X :=
    div_pos (mul_pos (div_pos (Real.log_pos one_lt_two) (by norm_num)) (by linarith))
      (Real.log_pos (by linarith))
  exact lt_of_lt_of_le hlow hb

theorem weight_sum (ps : Bool) (X : ℝ) :
    ∑ n ∈ Icc 1 ⌊X⌋₊, (mainSamplingWeight ps).value n = (mainBaseline ⌊X⌋₊ ps : ℝ) := by
  have h := mainSamplingWeight_sum ⌊X⌋₊ ps
  exact_mod_cast h

theorem integral_plawMeasure {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (ps : Bool) (X : ℝ) (f : ℕ → G) :
    ∫ n, f n ∂plawMeasure ps X =
      ∑ n ∈ Icc 1 ⌊X⌋₊, ((mainSamplingWeight ps).value n / (mainBaseline ⌊X⌋₊ ps : ℝ)) • f n := by
  unfold plawMeasure
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal]
    exact div_nonneg (weight_nonneg ps n) (Nat.cast_nonneg _)
  · intro n _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem plawMeasure_univ (ps : Bool) {X : ℝ} (hX : 2 ≤ X) : plawMeasure ps X Set.univ = 1 := by
  unfold plawMeasure
  rw [Measure.coe_finset_sum, Finset.sum_apply]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun n _ =>
    div_nonneg (weight_nonneg ps n) (Nat.cast_nonneg _), ← Finset.sum_div, weight_sum,
    div_self (baseline_pos ps hX).ne', ENNReal.ofReal_one]

instance plawMeasure_isProb (ps : Bool) (X : ℝ) [h : Fact (2 ≤ X)] :
    IsProbabilityMeasure (plawMeasure ps X) :=
  ⟨plawMeasure_univ ps h.out⟩

theorem plawExpect_eq_integral (ps : Bool) (X : ℝ) (f : ℕ → ℂ) :
    plawExpect ps X f = ∫ n, f n ∂plawMeasure ps X := by
  rw [integral_plawMeasure]
  unfold plawExpect
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Complex.real_smul]
  push_cast
  ring

theorem plawMean_eq_integral (ps : Bool) (X : ℝ) (f : ℕ → ℝ) :
    plawMean ps X f = ∫ n, f n ∂plawMeasure ps X := by
  rw [integral_plawMeasure]
  unfold plawMean
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [smul_eq_mul]
  ring

theorem plawMeasure_apply (ps : Bool) (X : ℝ) (A : Set ℕ) :
    (plawMeasure ps X A).toReal =
      ∑ n ∈ Icc 1 ⌊X⌋₊, (mainSamplingWeight ps).value n / (mainBaseline ⌊X⌋₊ ps : ℝ) *
        A.indicator 1 n := by
  classical
  unfold plawMeasure
  rw [Measure.coe_finset_sum, Finset.sum_apply, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (div_nonneg (weight_nonneg ps n) (Nat.cast_nonneg _)), Measure.dirac_apply' _
      (MeasurableSet.of_discrete)]
    by_cases hn : n ∈ A <;> simp [Set.indicator, hn]
  · intro n _
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

/-- `ν(E) = Pr_X(E)`. -/
theorem plawMeasure_eq_plawProb (ps : Bool) (X : ℝ) (E : ℕ → Prop) :
    (plawMeasure ps X {n | E n}).toReal = plawProb ps X E := by
  classical
  rw [plawMeasure_apply]
  unfold plawProb plawCount
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hn : E n <;> simp [Set.indicator, hn]

/-- The model probability: normalized Lebesgue measure on `[0, β^h)`. -/
def modelMeasure (β : ℝ) (h : ℕ) : Measure ℝ :=
  ENNReal.ofReal ((β ^ h)⁻¹) • volume.restrict (Set.Ico 0 (β ^ h))

theorem modelMeasure_univ {β : ℝ} (hβ : 0 < β) (h : ℕ) : modelMeasure β h Set.univ = 1 := by
  unfold modelMeasure
  have hp : 0 < β ^ h := pow_pos hβ h
  rw [Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, smul_eq_mul,
    ← ENNReal.ofReal_mul (inv_nonneg.2 hp.le), inv_mul_cancel₀ hp.ne', ENNReal.ofReal_one]

theorem modelMeasure_isProb {β : ℝ} (hβ : 0 < β) (h : ℕ) :
    IsProbabilityMeasure (modelMeasure β h) :=
  ⟨modelMeasure_univ hβ h⟩

theorem integral_modelMeasure {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {β : ℝ} (hβ : 0 < β) (h : ℕ) (f : ℝ → G) :
    ∫ x, f x ∂modelMeasure β h = (β ^ h)⁻¹ • ∫ x in Set.Ico 0 (β ^ h), f x := by
  unfold modelMeasure
  rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.2 (pow_pos hβ h).le)]

theorem integrable_modelMeasure {β : ℝ} (h : ℕ) {f : ℝ → ℂ}
    (hf : IntegrableOn f (Set.Ico 0 (β ^ h))) : Integrable f (modelMeasure β h) :=
  hf.smul_measure ENNReal.ofReal_ne_top

theorem integrable_modelMeasure_real {β : ℝ} (h : ℕ) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico 0 (β ^ h))) : Integrable f (modelMeasure β h) :=
  hf.smul_measure ENNReal.ofReal_ne_top

end GelfondSarnak.LocalLaws
