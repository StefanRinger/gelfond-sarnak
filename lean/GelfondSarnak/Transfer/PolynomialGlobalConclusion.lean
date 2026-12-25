import GelfondSarnak.Transfer.PolynomialOriginalProgressions
import GelfondSarnak.Transfer.PolynomialDyadicSummation
import GelfondSarnak.Targets.GlobalForInputs

/-! # The polynomial global conclusion from the original local construction

All analytic inputs are constructed by the original Type-I and Type-II chain. The fixed finite
profile constants precede every polynomial and frequency. Large dyadic blocks use the same
coefficient-uniform estimate; small blocks use their total geometric scale. The global statement and
its connection to the main theorem are in `Targets/Global.lean` and `Targets/Theorems.lean`.
-/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Polynomial Targets Arithmetic Filter

/-- Paper: b:glob-frequency-bookkeeping, b:digital-estimate. The exact
global logarithmic loss at exponent six is an ordinary sixth power for
the four nonunit weights, and remains one for the unit weight. -/
theorem globalLogLoss_six (weight : ArithmeticWeight) (N : ℕ) :
    globalLogLoss weight 6 N =
      if weight = .unit then 1 else Real.log (2 * (N : ℝ)) ^ 6 := by
  by_cases hweight : weight = .unit
  · simp only [globalLogLoss, hweight, ite_true]
  · simp only [globalLogLoss, hweight, ite_false]
    change Real.log (2 * (N : ℝ)) ^ ((6 : ℕ) : ℝ) = _
    exact Real.rpow_natCast (Real.log (2 * (N : ℝ))) 6

/-- Paper: b:glob-coefficient-uniformity, b:glob-frequency-bookkeeping, b:digital-estimate. The
coefficient-uniform polynomial estimate follows from the original local construction, exact
dependent-base merging, existing arithmetic transfer, and geometric dyadic summation. -/
theorem coefficientUniformConclusion_polynomial (data : GlobalData) (degree : ℕ)
    (hdegree : 2 ≤ degree) (leadingLower coefficientPower : ℝ)
    (hleadingLower : 0 < leadingLower) (hcoefficientPower : 0 < coefficientPower) :
    CoefficientUniformConclusion data degree leadingLower coefficientPower := by
  obtain ⟨epsilon, gain, C, hepsilon, hepsilonOne, hgain, hgainOne, hC, hinterval⟩ :=
    exists_polynomial_original_progression_estimates data degree hdegree
      leadingLower (2 * coefficientPower) hleadingLower
  obtain ⟨X0, hX0⟩ := eventually_atTop.mp hinterval
  have hrootTends : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop
  have hthreshold : ∀ᶠ N : ℕ in atTop, 2 ≤ N ∧ X0 ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
    (eventually_ge_atTop 2).and (hrootTends.eventually (eventually_ge_atTop X0))
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hthreshold
  let globalC := polynomialDyadicConstant * (204800 * C + 4)
  have hglobalC : 0 < globalC := mul_pos polynomialDyadicConstant_pos (by linarith)
  refine ⟨epsilon / 2, gain, globalC, 6, max 2 N0,
    by positivity, hgain, hglobalC, by norm_num, le_max_left _ _, ?_⟩
  intro N hN P hP positions hpositions frequency twist htwist cut weight
  have hNtwo : 2 ≤ N := (le_max_left _ _).trans hN
  have hNreal : (2 : ℝ) ≤ N := by exact_mod_cast hNtwo
  have hNone : (1 : ℝ) ≤ N := by linarith
  have hNpositive : (0 : ℝ) < N := by linarith
  have hrootThreshold := (hN0 N ((le_max_right _ _).trans hN)).2
  let L := globalLogLoss weight 6 N
  have hL : 0 ≤ L := by
    dsimp only [L]
    rw [globalLogLoss_six]
    split_ifs <;> positivity
  let s := 1 - gain * (globalDefect data frequency) ^ 2
  have hdefect := globalDefect_bounds data frequency
  have hs : 3 / 4 ≤ s := frequency_summation_exponent hgain.le hgainOne hdefect.1 hdefect.2
  have hsOne : s ≤ 1 := by
    dsimp only [s]
    have hnonnegative := mul_nonneg hgain.le (sq_nonneg (globalDefect data frequency))
    linarith
  let f := globalPhase data P.eval positions frequency twist
  have hbounded (n : ℕ) : ‖f n‖ ≤ 1 := by
    rw [show f n = digitWeightGlobalPhase data P.eval positions
      (fun a j digit => frequency a j * (digit : ℝ)) twist n from
        (digitWeightGlobalPhase_scalar data P.eval positions frequency twist n).symm]
    exact norm_digitWeightGlobalPhase_le_one data P.eval positions
      (fun a j digit => frequency a j * (digit : ℝ)) twist n
  let block (k : ℕ) := progressionWeightedIntervalSum f (originalDyadicCut cut N k)
    weight cut.modulus (cut.residue : ZMod cut.modulus)
  have hblockSmall (k : ℕ) (hk : k ∈ dyadicLevels N)
      (_hsmall : (2 : ℝ) ^ k < (N : ℝ) ^ (1 / 2 : ℝ)) :
      ‖block k‖ ≤ 2 * (2 : ℝ) ^ k * (2 * L) := by
    apply progression_interval_trivial_bound (dyadic_scale_bounds N (by omega) k hk).1
      (by positivity) f (originalDyadicCut cut N k) weight
    intro n hn
    have hweightBound : ‖(weight.value n : ℂ)‖ ≤ 2 * L := by
      by_cases hweight : weight = .unit
      · have hLunit : L = 1 := by simp only [L, globalLogLoss, hweight, ite_true]
        rw [hLunit, hweight]
        exact (norm_unit_arithmeticWeight_le_one n).trans (by norm_num)
      · have hnN : n ≤ N := (Finset.mem_filter.mp hn).2.1
        have hnReal : (n : ℝ) ≤ 2 * (N : ℝ) := by
          have : (n : ℝ) ≤ N := by exact_mod_cast hnN
          linarith
        have hLnonunit : L = Real.log (2 * (N : ℝ)) ^ 6 := by
          simp only [L, globalLogLoss_six, hweight, ite_false]
        rw [hLnonunit]
        exact (norm_arithmeticWeight_le_log hNone weight n hnReal).trans
          (one_add_log_le_two_log_six hNreal)
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hbounded n)).trans hweightBound
  have hblockLarge (k : ℕ) (hk : k ∈ dyadicLevels N)
      (hlarge : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ k) :
      ‖block k‖ ≤ (204800 * C * L) * ((2 : ℝ) ^ k) ^ s := by
    let X := (2 : ℝ) ^ k
    have hXbounds := dyadic_scale_bounds N (by omega) k hk
    have hXpositive : 0 < X := by positivity
    have hcoefficient : P.coeff degree = P.leadingCoeff := by rw [← hP.1]; rfl
    have hleading : leadingLower ≤ P.coeff degree := by rw [hcoefficient]; exact hP.2.1
    have hleadingUpper : P.coeff degree ≤ X ^ epsilon := by
      rw [hcoefficient]
      exact hP.2.2.1.trans (half_exponent_le_large_block (Nat.cast_nonneg N) hlarge hepsilon.le)
    have hcoefficients (i : ℕ) (hi : i < degree) : |P.coeff i| ≤ X ^ (2 * coefficientPower) :=
      (hP.2.2.2 i hi).trans
        (coefficient_power_le_large_block (Nat.cast_nonneg N) hlarge hcoefficientPower.le)
    have hpositionsBlock (a) (j) : (positions a j : ℝ) ≤ X ^ epsilon :=
      (hpositions.2 a j).trans
        (half_exponent_le_large_block (Nat.cast_nonneg N) hlarge hepsilon.le)
    letI : NeZero cut.modulus := ⟨by have := cut.modulus_pos; omega⟩
    have h := hX0 X (hrootThreshold.trans hlarge) P hP.1 hleading hleadingUpper
      hcoefficients positions hpositions.1 hpositionsBlock frequency twist htwist
      (originalDyadicCut cut N k) cut.modulus (cut.residue : ZMod cut.modulus)
    have hpower : X * X ^ (-gain * (globalDefect data frequency) ^ 2) = X ^ s := by
      rw [show s = 1 + (-gain * (globalDefect data frequency) ^ 2) by dsimp only [s]; ring,
        Real.rpow_add hXpositive, Real.rpow_one]
    by_cases hweight : weight = .unit
    · have hLunit : L = 1 := by simp only [L, globalLogLoss, hweight, ite_true]
      have hunit : ‖block k‖ ≤ C * X ^ s := by
        dsimp only [block]
        rw [hweight]
        simpa only [← mul_assoc, ← hpower] using h.1
      apply hunit.trans
      rw [hLunit, mul_one]
      exact mul_le_mul_of_nonneg_right (by linarith : C ≤ 204800 * C)
        (Real.rpow_nonneg (by positivity) _)
    · have hLnonunit : L = Real.log (2 * (N : ℝ)) ^ 6 := by
        simp only [L, globalLogLoss_six, hweight, ite_false]
      have hlog : Real.log (2 * X) ^ 6 ≤ L := by
        rw [hLnonunit]
        have hXtwo : 1 ≤ 2 * X := by
          change 1 ≤ 2 * (2 : ℝ) ^ k
          linarith [hXbounds.1]
        apply pow_le_pow_left₀ (Real.log_nonneg hXtwo)
        exact Real.log_le_log (by positivity)
          (mul_le_mul_of_nonneg_left hXbounds.2 (by norm_num))
      apply (h.2 weight hweight).trans
      calc
        _ = (204800 * C * X ^ s) * Real.log (2 * X) ^ 6 := by
          rw [← hpower]
          ring
        _ ≤ (204800 * C * X ^ s) * L :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = _ := by ring
  have hsum := dyadic_sum_of_large_block_saving N (by omega) s (204800 * C * L)
    (2 * L) hs hsOne (by positivity) (by positivity) block hblockSmall hblockLarge
  have hfull : ‖globalWeightedSum data P.eval positions frequency twist cut weight N‖ ≤
      globalC * (N : ℝ) ^ s * L := by
    rw [globalWeightedSum_eq_originalDyadicCuts]
    convert hsum using 1 <;> dsimp only [globalC] <;> ring
  have hpowerGlobal : (N : ℝ) ^ s = (N : ℝ) *
      Real.exp (-gain * (globalDefect data frequency) ^ 2 * Real.log (N : ℝ)) := by
    rw [show s = 1 + (-gain * (globalDefect data frequency) ^ 2) by dsimp only [s]; ring,
      Real.rpow_add hNpositive, Real.rpow_one, Real.rpow_def_of_pos hNpositive]
    congr 2
    ring
  rw [hpowerGlobal] at hfull
  convert hfull using 1 <;> ring

/-- Paper: b:glob-coefficient-uniformity, b:digital-estimate. The coefficient-uniform
polynomial statement `UniformPolynomialDigitalEstimate` holds. -/
theorem polynomial_uniformDigitalEstimate : ProofInputs.UniformPolynomialDigitalEstimate :=
  coefficientUniformConclusion_polynomial

/-- Paper: b:digital-estimate. The global digital estimate holds for all polynomial inputs.
-/
theorem polynomial_globalForInputs : GlobalForInputs polynomialInputs :=
  globalForInputs_polynomial_of_uniform polynomial_uniformDigitalEstimate

/-- Paper: master:B. The main conclusion for polynomial inputs,
deduced from Theorem B. -/
theorem polynomial_mainConclusion (data : MainData) (hinput : polynomialInputs data.input) :
    MainConclusion data :=
  mainConclusion_of_globalForInputs polynomial_globalForInputs data hinput

/-- Paper: b:thm-all-moduli, allmod:formula. The original all-moduli
main term and prime-start error follow for polynomial inputs through the
unchanged all-moduli bridge. -/
theorem polynomial_allModuliConclusion (data : AllModuliData)
    (hinput : polynomialInputs data.input) : AllModuliConclusion data :=
  allModuliConclusion_of_globalForInputs polynomial_globalForInputs data hinput

end GelfondSarnak.Transfer
