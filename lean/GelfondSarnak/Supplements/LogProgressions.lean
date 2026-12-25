import GelfondSarnak.Supplements.Statements
import GelfondSarnak.Unconditional.GRHProved
import GelfondSarnak.GRH.MangoldtProgressions
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Logarithmic ranges

The logarithmic range follows from the power-saving progression estimate `a:grh-progression`
(`GRH.progressionEstimate_of_GRH` with the proved Dirichlet GRH `Unconditional.grhDirichlet`,
i.e. `MainTheorems.progressionEstimate`): for large `X` one has `(log 2X)^B ≤ X^{1/20000}` and
`X^{-1/20000} ≤ (log 2X)^{-A}`; the bounded range is covered by the trivial bound.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open Filter

namespace GelfondSarnak.Supplements

open Targets

/-- A fixed real power of `log 2X` is eventually below any fixed positive power of `X`. -/
theorem exists_logTwo_rpow_le (k γ : ℝ) (hk : 0 ≤ k) (hγ : 0 < γ) :
    ∃ X₁ : ℝ, 2 ≤ X₁ ∧ ∀ X : ℝ, X₁ ≤ X → Real.log (2 * X) ^ k ≤ X ^ γ := by
  have hc : (0 : ℝ) < ((2 : ℝ) ^ k)⁻¹ := inv_pos.mpr (Real.rpow_pos_of_pos two_pos k)
  have hbound := (isLittleO_log_rpow_rpow_atTop k hγ).bound hc
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp hbound
  refine ⟨max X₁ 2, le_max_right _ _, fun X hX => ?_⟩
  have hX2 : 2 ≤ X := (le_max_right _ _).trans hX
  have hX0 : 0 < X := by linarith
  have h := hX₁ X ((le_max_left _ _).trans hX)
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlogX _),
    Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _)] at h
  have hlog2 : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  have hdouble : Real.log (2 * X) ≤ 2 * Real.log X := by
    rw [← Real.log_rpow hX0, show ((2 : ℝ) * X) = 2 * X from rfl]
    apply Real.log_le_log (by positivity)
    rw [show X ^ (2 : ℝ) = X * X by rw [show (2 : ℝ) = 1 + 1 by norm_num,
      Real.rpow_add hX0, Real.rpow_one]]
    nlinarith
  calc Real.log (2 * X) ^ k ≤ (2 * Real.log X) ^ k := Real.rpow_le_rpow hlog2 hdouble hk
    _ = (2 : ℝ) ^ k * Real.log X ^ k := Real.mul_rpow (by norm_num) hlogX
    _ ≤ (2 : ℝ) ^ k * (((2 : ℝ) ^ k)⁻¹ * X ^ γ) :=
        mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (by norm_num) _)
    _ = X ^ γ := by
        rw [← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos two_pos k).ne', one_mul]

/-- The three progression weights are bounded by `1 + log n`. -/
theorem progressionWeight_abs_le {weight : ArithmeticWeight}
    (hweight : GRH.IsProgressionWeight weight) {n : ℕ} (hn : 1 ≤ n) :
    |weight.value n| ≤ 1 + Real.log (n : ℝ) := by
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  rcases hweight with (rfl | rfl) | rfl
  · have h := ArithmeticFunction.abs_moebius_le_one (n := n)
    have h' : |((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast h
    simp only [ArithmeticWeight.value]
    linarith
  · simp only [ArithmeticWeight.value]
    rw [ArithmeticFunction.liouville_apply (by omega)]
    push_cast
    rw [abs_pow, abs_neg, abs_one, one_pow]
    linarith
  · simp only [ArithmeticWeight.value]
    rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    linarith [ArithmeticFunction.vonMangoldt_le_log (n := n)]

/-- The trivial bound for the difference of a progression sum and its main term. -/
theorem progression_trivial_bound {weight : ArithmeticWeight}
    (hweight : GRH.IsProgressionWeight weight) (modulus : ℕ) (hmodulus : 1 ≤ modulus)
    (residue : ZMod modulus) (lower upper : ℕ) (hlower : 1 ≤ lower) (bound : ℝ)
    (hbound : Real.log (upper : ℝ) ≤ bound) :
    ‖GRH.progressionSum weight lower upper modulus residue -
        GRH.progressionMainTerm weight lower upper modulus residue‖ ≤
      (upper : ℝ) * (2 + bound) := by
  classical
  have hcard : (((Finset.Icc lower upper).card : ℕ) : ℝ) ≤ upper := by
    rw [Nat.card_Icc]
    exact_mod_cast (by omega : upper + 1 - lower ≤ upper)
  have hbound0 : 0 ≤ bound := by
    rcases Nat.eq_zero_or_pos upper with h | h
    · simp only [h, Nat.cast_zero, Real.log_zero] at hbound; exact hbound
    · exact (Real.log_nonneg (by exact_mod_cast h)).trans hbound
  have hsum : ‖GRH.progressionSum weight lower upper modulus residue‖ ≤
      (upper : ℝ) * (1 + bound) := by
    unfold GRH.progressionSum
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n ∈ (Finset.Icc lower upper).filter (fun n : ℕ => (n : ZMod modulus) = residue),
          ‖((weight.value n : ℝ) : ℂ)‖
        ≤ ∑ n ∈ Finset.Icc lower upper, (1 + bound) := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => norm_nonneg _)).trans (Finset.sum_le_sum fun n hn => ?_)
          have hn' := Finset.mem_Icc.mp hn
          rw [Complex.norm_real, Real.norm_eq_abs]
          refine (progressionWeight_abs_le hweight (by omega)).trans ?_
          have : Real.log (n : ℝ) ≤ Real.log (upper : ℝ) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hn'.2)
          linarith
      _ = ((Finset.Icc lower upper).card : ℝ) * (1 + bound) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (upper : ℝ) * (1 + bound) := mul_le_mul_of_nonneg_right hcard (by linarith)
  have hmain : ‖GRH.progressionMainTerm weight lower upper modulus residue‖ ≤ (upper : ℝ) := by
    unfold GRH.progressionMainTerm
    split_ifs
    · have htot : (1 : ℝ) ≤ (Nat.totient modulus : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (by omega)
      rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]
      exact (div_le_self (Nat.cast_nonneg _) htot).trans hcard
    · simp
  calc _ ≤ ‖GRH.progressionSum weight lower upper modulus residue‖ +
        ‖GRH.progressionMainTerm weight lower upper modulus residue‖ := norm_sub_le _ _
    _ ≤ (upper : ℝ) * (1 + bound) + upper := add_le_add hsum hmain
    _ = (upper : ℝ) * (2 + bound) := by ring

/-- Logarithmic ranges. -/
theorem logProgressionsStatement_holds : LogProgressionsStatement := by
  intro A B hA hB
  have hγ : (0 : ℝ) < GRH.progressionExponent := by unfold GRH.progressionExponent; norm_num
  obtain ⟨C₀, hC₀, hest⟩ := GRH.progressionEstimate_of_GRH Unconditional.grhDirichlet
  obtain ⟨X₁, hX₁, hlogB⟩ := exists_logTwo_rpow_le B _ hB.le hγ
  obtain ⟨X₂, hX₂, hlogA⟩ := exists_logTwo_rpow_le A _ hA.le hγ
  set X₀ := max X₁ X₂ with hX₀
  have hX₀2 : 2 ≤ X₀ := hX₁.trans (le_max_left _ _)
  have hL₀ : 0 < Real.log (2 * X₀) := Real.log_pos (by linarith)
  set K := (2 + Real.log X₀) * Real.log (2 * X₀) ^ A with hK
  have hlogX₀ : 0 ≤ Real.log X₀ := Real.log_nonneg (by linarith)
  have hK0 : 0 ≤ K := mul_nonneg (by linarith) (Real.rpow_nonneg hL₀.le _)
  refine ⟨C₀ + K, by linarith, ?_⟩
  intro X hX modulus hmodulus hmodX residue lower upper hlower hupper weight hweight
  have hX0 : 0 < X := by linarith
  have hL : 0 < Real.log (2 * X) := Real.log_pos (by linarith)
  have hLA : 0 < Real.log (2 * X) ^ (-A) := Real.rpow_pos_of_pos hL _
  have hXL : 0 ≤ X * Real.log (2 * X) ^ (-A) := mul_nonneg hX0.le hLA.le
  by_cases hlarge : X₀ ≤ X
  · have hX2 : 2 ≤ X := hX₀2.trans hlarge
    have hmod : (modulus : ℝ) ≤ X ^ GRH.progressionExponent :=
      hmodX.trans (hlogB X ((le_max_left _ _).trans hlarge))
    have h := hest X hX2 modulus hmodulus hmod residue lower upper hlower hupper weight hweight
    have hsave : X ^ (-GRH.progressionExponent) ≤ Real.log (2 * X) ^ (-A) := by
      rw [Real.rpow_neg hX0.le, Real.rpow_neg hL.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hL _) (hlogA X ((le_max_right _ _).trans hlarge))
    have hpow : X ^ (1 - GRH.progressionExponent) = X * X ^ (-GRH.progressionExponent) := by
      rw [sub_eq_add_neg, Real.rpow_add hX0, Real.rpow_one]
    calc _ ≤ C₀ * X ^ (1 - GRH.progressionExponent) := h
      _ = C₀ * (X * X ^ (-GRH.progressionExponent)) := by rw [hpow]
      _ ≤ C₀ * (X * Real.log (2 * X) ^ (-A)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsave hX0.le) hC₀.le
      _ ≤ (C₀ + K) * X * Real.log (2 * X) ^ (-A) := by nlinarith
  · push Not at hlarge
    have hlogupper : Real.log (upper : ℝ) ≤ Real.log X₀ := by
      rcases Nat.eq_zero_or_pos upper with h | h
      · simp only [h, Nat.cast_zero, Real.log_zero]; exact hlogX₀
      · exact Real.log_le_log (by exact_mod_cast h) (hupper.trans hlarge.le)
    have htriv := progression_trivial_bound hweight modulus hmodulus residue lower upper hlower
      (Real.log X₀) hlogupper
    have hcompare : 1 ≤ Real.log (2 * X₀) ^ A * Real.log (2 * X) ^ (-A) := by
      rw [Real.rpow_neg hL.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hL _)]
      exact Real.rpow_le_rpow hL.le (Real.log_le_log (by linarith) (by linarith)) hA.le
    calc _ ≤ (upper : ℝ) * (2 + Real.log X₀) := htriv
      _ ≤ X * (2 + Real.log X₀) := mul_le_mul_of_nonneg_right hupper (by linarith)
      _ ≤ X * (2 + Real.log X₀) * (Real.log (2 * X₀) ^ A * Real.log (2 * X) ^ (-A)) :=
          le_mul_of_one_le_right (by positivity) hcompare
      _ = K * X * Real.log (2 * X) ^ (-A) := by rw [hK]; ring
      _ ≤ (C₀ + K) * X * Real.log (2 * X) ^ (-A) := by nlinarith

end GelfondSarnak.Supplements
