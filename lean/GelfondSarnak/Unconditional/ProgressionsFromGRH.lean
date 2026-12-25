import GelfondSarnak.GRH.MangoldtProgressions
import GelfondSarnak.ProofInputs

/-!
# Primes and the Möbius function in arithmetic progressions from `GRHDirichlet`

Uses `GelfondSarnak.GRH.progressionEstimate_of_GRH` to deduce the fixed-modulus
statements `ProofInputs.PrimeNumberTheoremInProgressions` and
`ProofInputs.MobiusCancellationInProgressions`.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Unconditional

open scoped BigOperators
open Classical Filter Topology GelfondSarnak.GRH

private lemma tendsto_const_mul_nat_rpow_neg (C α : ℝ) (hα : 0 < α) :
    Tendsto (fun N : ℕ => C * (N : ℝ) ^ (-α)) atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ => x ^ (-α)) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop hα
  have h2 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-α)) atTop (nhds 0) :=
    h1.comp tendsto_natCast_atTop_atTop
  simpa only [mul_zero] using h2.const_mul C

private lemma nat_rpow_progressionExponent_ge (R : ℕ) :
    ∀ᶠ N : ℕ in atTop, 2 ≤ (N : ℝ) ∧ (R : ℝ) ≤ (N : ℝ) ^ progressionExponent := by
  refine Filter.eventually_atTop.mpr ⟨max 2 (R ^ 20000), fun N hN => ?_⟩
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hNR : R ^ 20000 ≤ N := (le_max_right _ _).trans hN
  refine ⟨by exact_mod_cast hN2, ?_⟩
  have hR_nonneg : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hpow : (R : ℝ) ^ (20000 : ℝ) ≤ (N : ℝ) := by
    rw [show (20000 : ℝ) = ((20000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact_mod_cast hNR
  calc (R : ℝ) = ((R : ℝ) ^ (20000 : ℝ)) ^ ((1 / 20000 : ℝ)) := by
        rw [← Real.rpow_mul hR_nonneg]
        norm_num
    _ ≤ (N : ℝ) ^ (1 / 20000 : ℝ) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hR_nonneg _) hpow (by norm_num)
    _ = (N : ℝ) ^ progressionExponent := rfl

/-- `GRHDirichlet` implies `ProofInputs.PrimeNumberTheoremInProgressions` via
`GelfondSarnak.GRH.progressionEstimate_of_GRH`. -/
theorem primeNumberTheoremInProgressions_of_GRH
    (h : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet) :
    GelfondSarnak.ProofInputs.PrimeNumberTheoremInProgressions := by
  obtain ⟨C, hC, hest⟩ := progressionEstimate_of_GRH h
  intro R hR r
  let target : ℝ := if IsUnit r then (Nat.totient R : ℝ)⁻¹ else 0
  have hbound : ∀ᶠ N : ℕ in atTop,
      ‖(N : ℝ)⁻¹ * ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod R) = r),
          ArithmeticFunction.vonMangoldt n - target‖ ≤
        C * (N : ℝ) ^ (-progressionExponent) := by
    filter_upwards [nat_rpow_progressionExponent_ge R] with N ⟨hN2, hRN⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
    have hprog := hest (N : ℝ) hN2 R hR hRN r 1 N le_rfl le_rfl .vonMangoldt (Or.inr rfl)
    have hsum_cast : progressionSum .vonMangoldt 1 N R r =
        ((∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod R) = r),
          ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) := by
      simp [progressionSum, Targets.ArithmeticWeight.value]
    have hmain_cast : progressionMainTerm .vonMangoldt 1 N R r =
        (((N : ℝ) * target : ℝ) : ℂ) := by
      simp only [progressionMainTerm, true_and, Nat.card_Icc, Nat.add_sub_cancel, target]
      split_ifs with hu
      · simp [div_eq_mul_inv]
      · simp
    have hreal_diff :
        |(∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod R) = r),
            ArithmeticFunction.vonMangoldt n) - (N : ℝ) * target| ≤
          C * (N : ℝ) ^ (1 - progressionExponent) := by
      rw [hsum_cast, hmain_cast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hprog
      exact hprog
    rw [Real.norm_eq_abs]
    have hfactor :
        (N : ℝ)⁻¹ * ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod R) = r),
          ArithmeticFunction.vonMangoldt n - target =
        (N : ℝ)⁻¹ * ((∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod R) = r),
          ArithmeticFunction.vonMangoldt n) - (N : ℝ) * target) := by
      rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
    rw [hfactor, abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
    calc (N : ℝ)⁻¹ * |(∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod R) = r),
            ArithmeticFunction.vonMangoldt n) - (N : ℝ) * target|
        ≤ (N : ℝ)⁻¹ * (C * (N : ℝ) ^ (1 - progressionExponent)) :=
          mul_le_mul_of_nonneg_left hreal_diff (inv_pos.mpr hN_pos).le
      _ = C * ((N : ℝ)⁻¹ * (N : ℝ) ^ (1 - progressionExponent)) := by ring
      _ = C * (N : ℝ) ^ (-progressionExponent) := by
          congr 1
          rw [Real.rpow_sub hN_pos, Real.rpow_one, Real.rpow_neg hN_pos.le, div_eq_mul_inv,
            ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
  exact tendsto_sub_nhds_zero_iff.mp <| squeeze_zero_norm' hbound
    (tendsto_const_mul_nat_rpow_neg C progressionExponent (by norm_num [progressionExponent]))

/-- `GRHDirichlet` implies `ProofInputs.MobiusCancellationInProgressions` via
`GelfondSarnak.GRH.progressionEstimate_of_GRH`. -/
theorem mobiusCancellationInProgressions_of_GRH
    (h : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet) :
    GelfondSarnak.ProofInputs.MobiusCancellationInProgressions := by
  obtain ⟨C, hC, hest⟩ := progressionEstimate_of_GRH h
  intro R hR r
  have hbound : ∀ᶠ N : ℕ in atTop,
      ‖(N : ℝ)⁻¹ * ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod R) = r),
          (ArithmeticFunction.moebius n : ℝ)‖ ≤
        C * (N : ℝ) ^ (-progressionExponent) := by
    filter_upwards [nat_rpow_progressionExponent_ge R] with N ⟨hN2, hRN⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
    have hprog := hest (N : ℝ) hN2 R hR hRN r 1 N le_rfl le_rfl .moebius (Or.inl (Or.inl rfl))
    have hsum_cast : progressionSum .moebius 1 N R r =
        ((∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod R) = r),
          (ArithmeticFunction.moebius n : ℝ) : ℝ) : ℂ) := by
      simp [progressionSum, Targets.ArithmeticWeight.value]
    have hmain_zero : progressionMainTerm .moebius 1 N R r = 0 := by
      simp [progressionMainTerm]
    have hreal_diff :
        |∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod R) = r),
            (ArithmeticFunction.moebius n : ℝ)| ≤
          C * (N : ℝ) ^ (1 - progressionExponent) := by
      rw [hsum_cast, hmain_zero, sub_zero, Complex.norm_real, Real.norm_eq_abs] at hprog
      exact hprog
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
    calc (N : ℝ)⁻¹ * |∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod R) = r),
            (ArithmeticFunction.moebius n : ℝ)|
        ≤ (N : ℝ)⁻¹ * (C * (N : ℝ) ^ (1 - progressionExponent)) :=
          mul_le_mul_of_nonneg_left hreal_diff (inv_pos.mpr hN_pos).le
      _ = C * ((N : ℝ)⁻¹ * (N : ℝ) ^ (1 - progressionExponent)) := by ring
      _ = C * (N : ℝ) ^ (-progressionExponent) := by
          congr 1
          rw [Real.rpow_sub hN_pos, Real.rpow_one, Real.rpow_neg hN_pos.le, div_eq_mul_inv,
            ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
  exact squeeze_zero_norm' hbound
    (tendsto_const_mul_nat_rpow_neg C progressionExponent (by norm_num [progressionExponent]))

end GelfondSarnak.Unconditional
