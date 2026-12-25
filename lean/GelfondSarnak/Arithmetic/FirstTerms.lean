import GelfondSarnak.Arithmetic.TypeI

/-! The three exact first terms of the common convolution identity. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak
namespace Arithmetic
noncomputable section

/-- The first Mobius term vanishes on an interval above the truncation. -/
theorem firstTerm_moebius_eq_zero {X U : ℝ} (hUX : U < X)
    (interval : SummationInterval X) (f : ℕ → ℂ) :
    (∑ n ∈ interval.indices,
      (lowerPart U (ArithmeticFunction.moebius : ArithmeticFunction ℂ) *
        ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) *
          complexWeightFunction .moebius)) n * f n) = 0 := by
  rw [complexWeightFunction_moebius, zeta_convolve_moebius, mul_one]
  apply Finset.sum_eq_zero
  intro n hn
  simp [lowerPart_eq_zero_of_lt U _ n (hUX.trans_le (interval.lower n hn))]

/-- The first Mangoldt term is the exact logarithmically weighted Type-I sum. -/
theorem firstTerm_mangoldt_eq {X U : ℝ} (hX : 1 ≤ X)
    (interval : SummationInterval X) (f : ℕ → ℂ) :
    (∑ n ∈ interval.indices,
      (lowerPart U (ArithmeticFunction.moebius : ArithmeticFunction ℂ) *
        ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) *
          complexWeightFunction .vonMangoldt)) n * f n) =
      ∑ m ∈ Finset.Icc 1 ⌊2 * X⌋₊,
        lowerPart U (ArithmeticFunction.moebius : ArithmeticFunction ℂ) m * typeILogSum f interval m := by
  rw [zeta_convolve_mangoldt_complex, interval_convolution_sum hX]
  apply Finset.sum_congr rfl
  intro m _
  unfold typeILogSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  simp only [mapArithmeticFunction_apply, ArithmeticFunction.log_apply]
  split_ifs <;> simp [mul_assoc]

/-- Paper: a:weight-transfer.
The first Mangoldt term uses uniform subinterval Type I and only the harmonic divisor moment. -/
theorem firstTerm_mangoldt_bound {X U E C : ℝ} {f : ℕ → ℂ}
    (estimate : TypeIEstimate X U E C f) (hX : 1 ≤ X) (hU : 1 ≤ U)
    (hC : 0 ≤ C) (hE : 0 ≤ E) (interval : SummationInterval X) :
    ‖∑ n ∈ interval.indices,
      (lowerPart U (ArithmeticFunction.moebius : ArithmeticFunction ℂ) *
        ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) *
          complexWeightFunction .vonMangoldt)) n * f n‖ ≤
      2 * C * X * E * (1 + Real.log (2 * X)) ^ 2 := by
  classical
  rw [firstTerm_mangoldt_eq hX]
  have hlog : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  have hUU : U ≤ U ^ 2 := by nlinarith
  have hreciprocal : (∑ m ∈ Finset.Icc 1 ⌊2 * X⌋₊, (m : ℝ)⁻¹) ≤ 1 + Real.log (2 * X) := by
    have hinterval : Finset.Icc 1 ⌊2 * X⌋₊ = Finset.Ioc 0 ⌊2 * X⌋₊ := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [hinterval, ← harmonicSum, harmonicSum_eq_harmonic]
    exact harmonic_floor_le_one_add_log (2 * X) (by linarith)
  calc
    _ ≤ ∑ m ∈ Finset.Icc 1 ⌊2 * X⌋₊,
        ‖lowerPart U (ArithmeticFunction.moebius : ArithmeticFunction ℂ) m * typeILogSum f interval m‖ :=
      norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.Icc 1 ⌊2 * X⌋₊,
        2 * C * X * E * Real.log (2 * X) * (m : ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro m hm
      by_cases hmU : (m : ℝ) ≤ U
      · rw [norm_mul]
        calc
          _ ≤ ‖typeILogSum f interval m‖ := mul_le_of_le_one_left (norm_nonneg _)
            ((norm_lowerPart_le U _ m).trans (norm_moebius_le_one m))
          _ ≤ 2 * (C * (X / (m : ℝ)) * E) * Real.log (2 * X) :=
            typeILogSum_bound estimate hX hC hE interval m (Finset.mem_Icc.mp hm).1 (hmU.trans hUU)
          _ = _ := by ring
      · rw [lowerPart_eq_zero_of_lt U _ m (lt_of_not_ge hmU), zero_mul, norm_zero]
        positivity
    _ = (2 * C * X * E * Real.log (2 * X)) *
        ∑ m ∈ Finset.Icc 1 ⌊2 * X⌋₊, (m : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * C * X * E * Real.log (2 * X)) * (1 + Real.log (2 * X)) :=
      mul_le_mul_of_nonneg_left hreciprocal (by positivity)
    _ ≤ _ := by
      have hfactor : 0 ≤ 2 * C * X * E := by positivity
      nlinarith [mul_nonneg hfactor (by linarith : 0 ≤ 1 + Real.log (2 * X))]

/-- Each of the three algebraic weights obeys the common elementary coefficient bound. -/
theorem coreWeight_norm_le {X : ℝ} (hX : 1 ≤ X) (weight : Targets.ArithmeticWeight)
    (core : weight = .moebius ∨ weight = .liouville ∨ weight = .vonMangoldt)
    (n : ℕ) (hn : (n : ℝ) ≤ 2 * X) :
    ‖complexWeightFunction weight n‖ ≤ 1 + Real.log (2 * X) := by
  have hlog : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  rcases core with rfl | rfl | rfl
  · rw [complexWeightFunction_moebius, ArithmeticFunction.intCoe_apply]
    exact (norm_moebius_le_one n).trans (by linarith : (1 : ℝ) ≤ 1 + Real.log (2 * X))
  · rw [complexWeightFunction_liouville, ArithmeticFunction.intCoe_apply]
    exact (norm_liouville_le_one n).trans (by linarith : (1 : ℝ) ≤ 1 + Real.log (2 * X))
  · rw [complexWeightFunction_apply, Targets.ArithmeticWeight.value, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    apply ArithmeticFunction.vonMangoldt_le_log.trans
    by_cases hnzero : n = 0
    · simp [hnzero]; linarith
    · have h := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hnzero) hn
      linarith

end
end Arithmetic
end GelfondSarnak
