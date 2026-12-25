module

public import GelfondSarnak.Fourier.ArcFourier

@[expose] public section

/-! # Finite positive Fourier tests for simultaneous recurrence

Convolving an interval with its reflected interval gives nonnegative Fourier
coefficients. Applying the finite Fejér kernel preserves this positivity.
The resulting finite polynomial has constant coefficient equal to the arc
length and absolute coefficient sum at most one. This avoids an infinite
Fourier expansion in the quantitative recurrence argument.
-/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory Complex Finset
open scoped BigOperators ComplexConjugate

namespace GelfondSarnak.Fourier

/-- Paper: a:fejer, a:weyl-inverse. -/
theorem fourier_add_argument (n : ℤ) (x y : UnitAddCircle) :
    fourier n (x + y) = fourier n x * fourier n y := by
  simp only [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]

/-- Paper: a:fejer. A positive normalized kernel preserves the unit
bound of every set indicator. -/
theorem fejerSmoothedSet_le_one {L : ℕ} (hL : 0 < L)
    (A : Set UnitAddCircle) (x : UnitAddCircle) : fejerSmoothedSet L A x ≤ 1 := by
  have hK := (integrable_fejer_kernel L).comp_sub_left x
  have h := integral_mono_measure (Measure.restrict_le_self (μ := (volume : Measure UnitAddCircle))
    (s := A)) (Filter.Eventually.of_forall (fun y => fejer_kernel_nonneg L (x - y))) hK
  rw [integral_sub_left_eq_self (fejerKernel L) volume x, integral_fejer_kernel hL] at h
  exact h

/-- A finite positive Fourier approximation to the normalized arc correlation. -/
def positiveArcKernel (L : ℕ) (I : CircleArc) (x : UnitAddCircle) : ℝ :=
  (∫ y in I.toSet, fejerSmoothedSet L I.toSet (x + y)) / I.length

/-- Its nonnegative finite Fourier coefficients. -/
def positiveArcCoefficient (L : ℕ) (I : CircleArc) (n : ℤ) : ℝ :=
  fejerWeight L n * ‖∫ y in I.toSet, fourier (-n) y‖ ^ 2 / I.length

/-- Paper: a:fejer, a:weyl-inverse. -/
theorem positiveArcCoefficient_nonneg (L : ℕ) (I : CircleArc) (n : ℤ) :
    0 ≤ positiveArcCoefficient L I n := by
  unfold positiveArcCoefficient
  exact div_nonneg (mul_nonneg (fejer_weight_nonneg _ _) (sq_nonneg _)) I.length_nonneg

/-- Paper: a:fejer, a:weyl-inverse. -/
theorem positiveArcKernel_nonneg (L : ℕ) (I : CircleArc) (x : UnitAddCircle) :
    0 ≤ positiveArcKernel L I x :=
  div_nonneg (integral_nonneg (fun _ => fejerSmoothedSet_nonneg _ _ _)) I.length_nonneg

/-- Paper: a:fejer, a:weyl-inverse. -/
theorem positiveArcKernel_le_one {L : ℕ} (hL : 0 < L) (I : CircleArc)
    (hI : 0 < I.length) (x : UnitAddCircle) : positiveArcKernel L I x ≤ 1 := by
  have hcont : Continuous fun y : UnitAddCircle => fejerSmoothedSet L I.toSet (x + y) :=
    (continuous_fejerSmoothedSet L _).comp (continuous_const.add continuous_id)
  have hint : IntegrableOn (fun y : UnitAddCircle => fejerSmoothedSet L I.toSet (x + y))
      I.toSet := hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply (div_le_iff₀ hI).mpr
  change (∫ y in I.toSet, fejerSmoothedSet L I.toSet (x + y)) ≤ 1 * I.length
  calc
    _ ≤ ∫ _y in I.toSet, (1 : ℝ) :=
      integral_mono hint (integrable_const _) (fun _ => fejerSmoothedSet_le_one hL _ _)
    _ = _ := by
      simp only [setIntegral_const, smul_eq_mul, mul_one, one_mul, measureReal_def,
        I.volume_toSet, ENNReal.toReal_ofReal I.length_nonneg]

/-- Paper: a:fejer, a:weyl-inverse. Exact finite Fourier expansion with
nonnegative coefficients; no convergence statement is needed. -/
theorem positiveArcKernel_expansion (L : ℕ) (I : CircleArc) (x : UnitAddCircle) :
    (positiveArcKernel L I x : ℂ) =
      ∑ n ∈ fejerFrequencies L, (positiveArcCoefficient L I n : ℂ) * fourier n x := by
  classical
  unfold positiveArcKernel
  rw [Complex.ofReal_div, ← integral_complex_ofReal]
  simp_rw [fejerSmoothedSet_expansion, fourier_add_argument, ← mul_assoc]
  have hint (n : ℤ) : Integrable
      (fun y : UnitAddCircle => fejerSetCoefficient L I.toSet n * fourier n x * fourier n y)
      (volume.restrict I.toSet) :=
    ((fourier n).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _
  rw [integral_finsetSum _ (fun n _ => hint n), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro n _
  rw [integral_const_mul]
  have hconj : (∫ y in I.toSet, fourier n y) =
      conj (∫ y in I.toSet, fourier (-n) y) := by
    rw [← integral_conj]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun y => by simp [fourier_neg])
  rw [hconj]
  unfold positiveArcCoefficient fejerSetCoefficient
  push_cast
  rw [← Complex.ofReal_pow, Complex.sq_norm, ← Complex.mul_conj]
  ring

/-- Paper: a:weyl-inverse. The exact constant term equals the arc length. -/
theorem positiveArcCoefficient_zero {L : ℕ} (hL : 0 < L) (I : CircleArc)
    (hI : 0 < I.length) : positiveArcCoefficient L I 0 = I.length := by
  unfold positiveArcCoefficient
  rw [fejer_weight_zero hL]
  simp only [neg_zero, fourier_zero, setIntegral_const, Complex.norm_real,
    Real.norm_eq_abs, norm_smul, norm_one, mul_one, one_mul, measureReal_def,
    I.volume_toSet, ENNReal.toReal_ofReal I.length_nonneg, abs_of_nonneg I.length_nonneg]
  field_simp

/-- Paper: a:weyl-inverse. The absolute coefficient sum is at most one. -/
theorem sum_positiveArcCoefficient_le_one {L : ℕ} (hL : 0 < L) (I : CircleArc)
    (hI : 0 < I.length) :
    (∑ n ∈ fejerFrequencies L, positiveArcCoefficient L I n) ≤ 1 := by
  have hexp := positiveArcKernel_expansion L I 0
  simp only [fourier_eval_zero, mul_one, ← Complex.ofReal_sum] at hexp
  have hreal := Complex.ofReal_injective hexp
  rw [← hreal]
  exact positiveArcKernel_le_one hL I hI 0

end GelfondSarnak.Fourier
