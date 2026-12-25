import GelfondSarnak.GRH.PolynomialDyadicArcs
import GelfondSarnak.GRH.PolynomialProgressions
import GelfondSarnak.Arithmetic.Dyadic
import Mathlib.Algebra.Field.GeomSum

/-! # Exact dyadic summation for the signed polynomial induction -/

set_option autoImplicit false
open scoped BigOperators

namespace GelfondSarnak.GRH

noncomputable section

/-- Paper: a:polynomial-twist. Every positive integer interval is
partitioned exactly by the logarithmic dyadic index, including both
original endpoints. -/
theorem sum_interval_dyadic (f : ℕ → ℂ) (N lower upper : ℕ)
    (hupper : upper ≤ N) :
    (∑ n ∈ Finset.Icc lower upper, f n) =
      ∑ level ∈ Arithmetic.dyadicLevels N,
        ∑ n ∈ (Finset.Icc lower upper).filter (fun n => Nat.log 2 n = level), f n := by
  symm
  apply Finset.sum_fiberwise_of_maps_to
  intro n hn
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le
    (Nat.log_mono_right ((Finset.mem_Icc.mp hn).2.trans hupper)))

/-- Paper: a:polynomial-twist. Intersecting with one dyadic block
produces the exact closed interval used by the local minor-arc input. -/
theorem polynomial_dyadic_slice_eq (lower upper level : ℕ) (hlower : 1 ≤ lower) :
    (Finset.Icc lower upper).filter (fun n => Nat.log 2 n = level) =
      Finset.Icc (max lower (2 ^ level)) (min upper (2 ^ (level + 1) - 1)) := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hnlower, hnupper⟩, hlog⟩
    have hblock := (Arithmetic.mem_dyadicBlock_iff n level (by omega)).mpr hlog
    have hb := Finset.mem_Ico.mp hblock
    exact ⟨max_le hnlower hb.1, le_min hnupper (by omega)⟩
  · rintro ⟨hnlower, hnupper⟩
    have hnlower' := (max_le_iff.mp hnlower).1
    have hblockLower := (max_le_iff.mp hnlower).2
    have hnupper' := (le_min_iff.mp hnupper).1
    have hblockUpper := (le_min_iff.mp hnupper).2
    have hpower : 0 < (2 : ℕ) ^ (level + 1) := by positivity
    refine ⟨⟨hnlower', hnupper'⟩, ?_⟩
    apply (Arithmetic.mem_dyadicBlock_iff n level (by omega)).mp
    exact Finset.mem_Ico.mpr ⟨hblockLower, by omega⟩

/-- Paper: a:polynomial-twist. The dyadic power sum is genuinely
geometric; the number of blocks introduces no logarithmic loss. -/
theorem dyadic_rpow_sum_le (N : ℕ) (hN : 0 < N) (exponent : ℝ)
    (hexponent : 0 < exponent) :
    (∑ level ∈ Arithmetic.dyadicLevels N,
      (2 * (((2 : ℕ) ^ level : ℕ) : ℝ)) ^ exponent) ≤
        ((2 : ℝ) ^ exponent) ^ 2 / ((2 : ℝ) ^ exponent - 1) * (N : ℝ) ^ exponent := by
  let ratio : ℝ := (2 : ℝ) ^ exponent
  have hratio : 1 < ratio := Real.one_lt_rpow (by norm_num) hexponent
  have hratioPositive : 0 < ratio := zero_lt_one.trans hratio
  have hdenominator : 0 < ratio - 1 := sub_pos.mpr hratio
  have hterm (level : ℕ) :
      (2 * (((2 : ℕ) ^ level : ℕ) : ℝ)) ^ exponent = ratio * ratio ^ level := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast_mul (by norm_num), mul_comm (level : ℝ) exponent,
      Real.rpow_mul_natCast (by norm_num)]
  have hpowerIdentity (level : ℕ) : ratio ^ level = ((2 : ℝ) ^ level) ^ exponent := by
    rw [← Real.rpow_natCast_mul (by norm_num), mul_comm (level : ℝ) exponent,
      Real.rpow_mul_natCast (by norm_num)]
  have hpowLog : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hN.ne'
  have hbaseBound : (2 : ℝ) ^ (Nat.log 2 N + 1) ≤ 2 * (N : ℝ) := by
    rw [pow_succ]
    nlinarith [hpowLog]
  have hratioPower : ratio ^ (Nat.log 2 N + 1) ≤ ratio * (N : ℝ) ^ exponent := by
    rw [hpowerIdentity]
    calc
      _ ≤ (2 * (N : ℝ)) ^ exponent := Real.rpow_le_rpow (by positivity) hbaseBound hexponent.le
      _ = _ := by rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg N)]
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  change ratio * (∑ level ∈ Finset.range (Nat.log 2 N + 1), ratio ^ level) ≤ _
  rw [geom_sum_eq hratio.ne' (Nat.log 2 N + 1)]
  calc
    _ ≤ ratio * (ratio ^ (Nat.log 2 N + 1) / (ratio - 1)) := by
      apply mul_le_mul_of_nonneg_left _ hratioPositive.le
      exact div_le_div_of_nonneg_right (by linarith) hdenominator.le
    _ ≤ ratio * ((ratio * (N : ℝ) ^ exponent) / (ratio - 1)) := by
      apply mul_le_mul_of_nonneg_left _ hratioPositive.le
      exact div_le_div_of_nonneg_right hratioPower hdenominator.le
    _ = _ := by dsimp [ratio]; ring

/-- Paper: a:polynomial-twist. The uniform dyadic estimate implies
the full unprogressed interval estimate with the same power exponent. -/
theorem unprogressedPolynomialTwistEstimate_of_dyadic (degree : ℕ)
    (dyadic : DyadicPolynomialTwistEstimate degree) :
    UnprogressedPolynomialTwistEstimate degree := by
  obtain ⟨C, hC, hdyadic⟩ := dyadic
  let exponent : ℝ := 1 - polynomialExponent degree
  have hexponent : 0 < exponent := by
    dsimp [exponent]
    linarith [polynomialExponent_lt_half degree]
  let geometricConstant : ℝ := ((2 : ℝ) ^ exponent) ^ 2 / ((2 : ℝ) ^ exponent - 1)
  have hgeometric : 0 < geometricConstant := by
    dsimp [geometricConstant]
    exact div_pos (by positivity) (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hexponent))
  refine ⟨C * geometricConstant, mul_pos hC hgeometric, ?_⟩
  intro N hN polynomial hpolynomial lower upper hlower hupper weight hweight
  rw [sum_interval_dyadic _ N lower upper hupper]
  calc
    _ ≤ ∑ level ∈ Arithmetic.dyadicLevels N,
        ‖∑ n ∈ (Finset.Icc lower upper).filter (fun n => Nat.log 2 n = level),
          (weight.value n : ℂ) * e (polynomial.eval (n : ℝ))‖ := norm_sum_le _ _
    _ ≤ ∑ level ∈ Arithmetic.dyadicLevels N,
        C * (2 * (((2 : ℕ) ^ level : ℕ) : ℝ)) ^ exponent := by
      apply Finset.sum_le_sum
      intro level _
      rw [polynomial_dyadic_slice_eq lower upper level hlower]
      apply hdyadic (2 ^ level) (by
        have hpositive : 0 < (2 : ℕ) ^ level := by positivity
        omega) polynomial hpolynomial
        (max lower (2 ^ level)) (min upper (2 ^ (level + 1) - 1)) (le_max_right _ _)
      · have hpower : 0 < (2 : ℕ) ^ (level + 1) := by positivity
        have hmin := min_le_right upper (2 ^ (level + 1) - 1)
        rw [pow_succ] at hpower hmin
        omega
      · exact hweight
    _ = C * (∑ level ∈ Arithmetic.dyadicLevels N,
        (2 * (((2 : ℕ) ^ level : ℕ) : ℝ)) ^ exponent) := (Finset.mul_sum _ _ _).symm
    _ ≤ C * (geometricConstant * (N : ℝ) ^ exponent) :=
      mul_le_mul_of_nonneg_left (dyadic_rpow_sum_le N (by omega) exponent hexponent) hC.le
    _ = _ := by dsimp [exponent]; ring

end
end GelfondSarnak.GRH
