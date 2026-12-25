import GelfondSarnak.LocalLaws.MixedStatements
import GelfondSarnak.Arithmetic.PrimeBounds
import GelfondSarnak.Foundation.CharactersCore

/-!
# Mixed laws: basic facts on samples, characters and polynomial values

Elementary lemmas used in the files `Mixed*`: the character `eR` is `e`; the sample weights,
sizes and the sample probability measure; residue indicators by finite Fourier expansion;
values of integer-valued polynomials.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.Targets MeasureTheory
open scoped BigOperators

/-! ## Characters -/

/-- The character `eR` is the character `e` (copy of `PisotNumeration.eR_eq_e`,
`PisotNumeration/CAperPhase.lean`). -/
theorem mixed_eR_eq_e (t : ℝ) : eR t = GelfondSarnak.e t := by
  rw [eR, GelfondSarnak.e_eq_exp]
  congr 1
  push_cast
  ring

theorem mixed_eR_add (x y : ℝ) : eR (x + y) = eR x * eR y := by
  simp only [mixed_eR_eq_e, GelfondSarnak.e_add]

@[simp] theorem mixed_norm_eR (x : ℝ) : ‖eR x‖ = 1 := by
  rw [mixed_eR_eq_e, GelfondSarnak.norm_e]

theorem mixed_eR_zero : eR 0 = 1 := by
  rw [mixed_eR_eq_e, GelfondSarnak.e_zero]

theorem mixed_eR_nat_mul (k : ℕ) (x : ℝ) : eR ((k : ℝ) * x) = eR x ^ k := by
  rw [mixed_eR_eq_e, mixed_eR_eq_e, GelfondSarnak.e_nat_mul]

theorem mixed_eR_eq_one_iff (x : ℝ) : eR x = 1 ↔ ∃ z : ℤ, x = (z : ℝ) := by
  rw [mixed_eR_eq_e, GelfondSarnak.e_eq_one_iff]

theorem mixed_distZ_eq_circleNorm (t : ℝ) : distZ t = GelfondSarnak.circleNorm t := by
  rw [distZ, GelfondSarnak.circleNorm_eq_abs_sub_round]

/-- Finite Fourier expansion of a residue condition: for `d ≥ 1` and integers `m, b`,
`1_{m ≡ b (mod d)} = d⁻¹ ∑_{k < d} e(k (m − b)/d)`. -/
theorem mixed_residue_indicator (d : ℕ) (hd : 1 ≤ d) (m b : ℤ) :
    (if m ≡ b [ZMOD (d : ℤ)] then (1 : ℂ) else 0) =
      ((d : ℂ))⁻¹ * ∑ k ∈ Finset.range d, eR ((k : ℝ) * (((m - b : ℤ) : ℝ) / d)) := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  simp_rw [mixed_eR_nat_mul]
  set ζ := eR (((m - b : ℤ) : ℝ) / d) with hζ
  split_ifs with hmod
  · obtain ⟨c, hc⟩ : (d : ℤ) ∣ m - b := (Int.ModEq.dvd hmod.symm)
    have h1 : ζ = 1 := by
      rw [hζ, mixed_eR_eq_one_iff]
      refine ⟨c, ?_⟩
      rw [hc]; push_cast; field_simp
    simp [h1, hdC]
  · have hne : ζ ≠ 1 := by
      intro h1
      rw [hζ, mixed_eR_eq_one_iff] at h1
      obtain ⟨z, hz⟩ := h1
      apply hmod
      have : ((m - b : ℤ) : ℝ) = (d : ℝ) * z := by
        field_simp at hz; linarith
      have hz' : m - b = (d : ℤ) * z := by exact_mod_cast this
      exact (Int.modEq_iff_dvd.mpr ⟨z, by linarith⟩).symm
    have hpow : ζ ^ d = 1 := by
      rw [hζ, ← mixed_eR_nat_mul, mixed_eR_eq_one_iff]
      exact ⟨m - b, by field_simp⟩
    rw [geom_sum_eq hne, hpow, sub_self, zero_div, mul_zero]

/-! ## Sample weights, sizes and measures -/

theorem mixed_sampleWeight_nonneg (b : Bool) (n : ℕ) : 0 ≤ (sampleWeight b).value n := by
  cases b <;> simp only [sampleWeight, ArithmeticWeight.value, Bool.false_eq_true,
    ↓reduceIte] <;> split_ifs <;> norm_num

theorem mixed_sampleWeight_le_one (b : Bool) (n : ℕ) : (sampleWeight b).value n ≤ 1 := by
  cases b <;> simp only [sampleWeight, ArithmeticWeight.value, Bool.false_eq_true,
    ↓reduceIte] <;> split_ifs <;> norm_num

theorem mixed_sum_sampleWeight (b : Bool) (X : ℝ) :
    ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (sampleWeight b).value n = sampleSize b X := by
  cases b
  · simp only [sampleWeight, sampleSize, ArithmeticWeight.value, Bool.false_eq_true,
      ↓reduceIte]
    have h : ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (if n = 0 then (0 : ℝ) else 1) =
        ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (1 : ℝ) :=
      Finset.sum_congr rfl fun n hn => by
        rw [ite_eq_right_iff.mpr (fun h0 => by simp at hn; omega)]
    rw [h]
    simp
  · simp only [sampleWeight, sampleSize, ArithmeticWeight.value, ↓reduceIte, primeCount]
    rw [Finset.sum_boole]

theorem mixed_floor_ge_half {X : ℝ} (hX : 2 ≤ X) : X / 2 ≤ (⌊X⌋₊ : ℝ) := by
  have h := Nat.lt_floor_add_one X
  linarith

theorem mixed_two_le_floor {X : ℝ} (hX : 2 ≤ X) : 2 ≤ ⌊X⌋₊ :=
  Nat.le_floor (by exact_mod_cast hX)

/-- `B(X) ≥ (log 2/6) X / log X` for `X ≥ 2`, in both samples. -/
theorem mixed_sampleSize_lower (b : Bool) {X : ℝ} (hX : 2 ≤ X) :
    Real.log 2 / 6 * X / Real.log X ≤ sampleSize b X := by
  have hlogX : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogXpos : 0 < Real.log X := lt_of_lt_of_le hlog2 hlogX
  have hN := mixed_floor_ge_half hX
  have hN2 := mixed_two_le_floor hX
  cases b
  · simp only [sampleSize, Bool.false_eq_true, ↓reduceIte]
    rw [div_le_iff₀ hlogXpos]
    have : Real.log 2 / 6 * X ≤ X / 2 * Real.log 2 := by nlinarith
    nlinarith
  · simp only [sampleSize, ↓reduceIte]
    have hpc := Arithmetic.primeCount_lower ⌊X⌋₊
    rcases Nat.lt_or_ge ⌊X⌋₊ 3 with h3 | h3
    · have hN2' : ⌊X⌋₊ = 2 := by omega
      have hX3 : X < 3 := by
        have := Nat.lt_floor_add_one X
        rw [hN2'] at this; push_cast at this; linarith
      rw [hN2']
      have hc : primeCount 2 = 1 := by decide
      rw [hc]
      rw [div_le_iff₀ hlogXpos]
      push_cast
      nlinarith
    · have hp := hpc h3
      have hlogN : Real.log (⌊X⌋₊ : ℝ) ≤ Real.log X :=
        Real.log_le_log (by positivity) (Nat.floor_le (by linarith))
      have hlogNpos : 0 < Real.log (⌊X⌋₊ : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < ⌊X⌋₊ by omega))
      refine le_trans ?_ hp
      rw [div_le_div_iff₀ hlogXpos hlogNpos]
      have h1 : Real.log 2 / 6 * X * Real.log (⌊X⌋₊ : ℝ) ≤
          Real.log 2 / 6 * X * Real.log X := by
        apply mul_le_mul_of_nonneg_left hlogN; positivity
      have h2 : Real.log 2 / 6 * X ≤ Real.log 2 / 3 * (⌊X⌋₊ : ℝ) := by nlinarith
      nlinarith

theorem mixed_sampleSize_pos (b : Bool) {X : ℝ} (hX : 2 ≤ X) : 0 < sampleSize b X := by
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact lt_of_lt_of_le (by positivity) (mixed_sampleSize_lower b hX)

theorem mixed_sampleSize_nonneg (b : Bool) (X : ℝ) : 0 ≤ sampleSize b X := by
  cases b <;> simp [sampleSize]

theorem mixed_sampleSize_le (b : Bool) {X : ℝ} (hX : 0 ≤ X) : sampleSize b X ≤ X := by
  have hfl : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX
  cases b
  · simpa [sampleSize] using hfl
  · simp only [sampleSize, ↓reduceIte, primeCount]
    refine le_trans ?_ hfl
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)

/-- The sample probability measure on `ℕ`: mass `h(n)/B(X)` at each `n ∈ [1, X]`. -/
def mixedSampleMeasure (b : Bool) (X : ℝ) : Measure ℕ :=
  ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
    ENNReal.ofReal ((sampleWeight b).value n / sampleSize b X) • Measure.dirac n

theorem mixedSampleMeasure_apply (b : Bool) (X : ℝ) (s : Set ℕ) :
    mixedSampleMeasure b X s = ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
      ENNReal.ofReal ((sampleWeight b).value n / sampleSize b X) * s.indicator 1 n := by
  simp only [mixedSampleMeasure, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.of_discrete)]

theorem mixedSampleMeasure_univ (b : Bool) {X : ℝ} (hX : 2 ≤ X) :
    mixedSampleMeasure b X Set.univ = 1 := by
  rw [mixedSampleMeasure_apply]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  have hB := mixed_sampleSize_pos b hX
  rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ =>
    div_nonneg (mixed_sampleWeight_nonneg b n) hB.le)]
  rw [← Finset.sum_div, mixed_sum_sampleWeight, div_self hB.ne', ENNReal.ofReal_one]

instance mixedSampleMeasure_isProb (b : Bool) (X : ℝ) [Fact (2 ≤ X)] :
    IsProbabilityMeasure (mixedSampleMeasure b X) :=
  ⟨mixedSampleMeasure_univ b (Fact.out)⟩

theorem mixedSampleMeasure_isProbabilityMeasure (b : Bool) {X : ℝ} (hX : 2 ≤ X) :
    IsProbabilityMeasure (mixedSampleMeasure b X) :=
  ⟨mixedSampleMeasure_univ b hX⟩

theorem mixed_integrable_sampleMeasure {E : Type} [NormedAddCommGroup E] (b : Bool) (X : ℝ)
    (f : ℕ → E) : Integrable f (mixedSampleMeasure b X) := by
  unfold mixedSampleMeasure
  refine integrable_finsetSum_measure.mpr fun n _ => ?_
  refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
  exact integrable_dirac (by simp)

theorem mixed_integral_sampleMeasure {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (b : Bool) (X : ℝ) (f : ℕ → E) :
    ∫ n, f n ∂(mixedSampleMeasure b X) =
      ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ((sampleWeight b).value n / sampleSize b X) • f n := by
  unfold mixedSampleMeasure
  rw [integral_finsetSum_measure (fun n _ => Integrable.smul_measure
    (integrable_dirac (by simp)) ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [integral_smul_measure, integral_dirac]
  have hnn : 0 ≤ (sampleWeight b).value n / sampleSize b X :=
    div_nonneg (mixed_sampleWeight_nonneg b n) (mixed_sampleSize_nonneg b X)
  rw [ENNReal.toReal_ofReal hnn]

theorem mixed_integral_sampleMeasure_complex (b : Bool) (X : ℝ) (f : ℕ → ℂ) :
    ∫ n, f n ∂(mixedSampleMeasure b X) = sampleMean b X f := by
  rw [mixed_integral_sampleMeasure, sampleMean, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Complex.real_smul]
  push_cast
  ring

theorem mixed_integral_sampleMeasure_real (b : Bool) (X : ℝ) (f : ℕ → ℝ) :
    ∫ n, f n ∂(mixedSampleMeasure b X) = sampleMeanR b X f := by
  rw [mixed_integral_sampleMeasure, sampleMeanR, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [smul_eq_mul]
  ring

theorem mixedSampleMeasure_real_apply (b : Bool) (X : ℝ) (E : ℕ → Prop) :
    (mixedSampleMeasure b X {n | E n}).toReal = sampleProb b X E := by
  classical
  have h := integral_indicator_one (μ := mixedSampleMeasure b X)
    (MeasurableSet.of_discrete : MeasurableSet {n | E n})
  rw [measureReal_def] at h
  rw [← h, mixed_integral_sampleMeasure_real, sampleProb]
  rfl

/-! ## Values of integer-valued polynomials -/

/-- The real polynomial of `P`. -/
def mixedRealPoly (P : Polynomial ℚ) : Polynomial ℝ := P.map (algebraMap ℚ ℝ)

theorem mixed_intEval_eq_of_pos {P : Polynomial ℚ} (hP : IntValuedPos P) {n : ℕ} (hn : 1 ≤ n) :
    ((intEval P n : ℤ) : ℚ) = P.eval (n : ℚ) := by
  obtain ⟨m, hm⟩ := hP n hn
  rw [intEval, hm, Int.floor_intCast]

theorem mixed_intEval_cast_real {P : Polynomial ℚ} (hP : IntValuedPos P) {n : ℕ} (hn : 1 ≤ n) :
    ((intEval P n : ℤ) : ℝ) = (mixedRealPoly P).eval (n : ℝ) := by
  rw [mixedRealPoly, Polynomial.eval_natCast_map, ← mixed_intEval_eq_of_pos hP hn]
  simp

theorem mixedRealPoly_natDegree (P : Polynomial ℚ) : (mixedRealPoly P).natDegree = P.natDegree :=
  Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective _

end GelfondSarnak.LocalLaws
