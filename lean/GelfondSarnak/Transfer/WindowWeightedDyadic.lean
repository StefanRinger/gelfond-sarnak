import GelfondSarnak.Transfer.WindowArithmeticConnection
import GelfondSarnak.Transfer.PolynomialJointArithmetic
import GelfondSarnak.Targets.PowerSaving

/-! # All weighted window conclusions from the actual twisted arithmetic inputs

The common weight transfer and its logarithm-absorption theorem are reused. A positive fixed window
gain absorbs the weighted logarithms, including the extra prime-start normalization. Progressions
keep both genuine bilinear interfaces and the original cutoff parameter.
-/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Targets Arithmetic Filter

/-- Paper: b:thm-window-transfer, a:weight-transfer. Actual
twist-uniform Type-I/II inputs imply the complete unchanged dyadic target,
including arbitrary progressions and the prime denominator. This is an
arithmetic implication; local substitution supplies its displayed inputs. -/
theorem windowDyadicConclusion_of_twisted_estimates
    (parameters : WindowTransferParameters) (sequence : ℝ → ℕ → ℂ)
    (twistDegree : ℕ) (hdegree : 1 ≤ twistDegree)
    (hbounded : ∀ (X : ℝ) (n : ℕ), X ≤ (n : ℝ) → (n : ℝ) < 2 * X →
      ‖sequence X n‖ ≤ 1)
    {gain C threshold : ℝ} (hgain : 0 < gain) (hgainQuarter : gain ≤ 1 / 4)
    (hC : 1 ≤ C)
    (hestimates : ∀ X : ℝ, threshold ≤ X → ∀ twist : Polynomial ℝ,
      twist.natDegree ≤ twistDegree →
      TypeIEstimate X (X ^ parameters.cutoffPower) (X ^ (-gain)) C
        (windowTwistedSequence X sequence twist) ∧
      TypeIIEstimate X (X ^ parameters.cutoffPower) (X ^ (-gain)) C
        (windowTwistedSequence X sequence twist)) :
    WindowDyadicConclusion parameters sequence twistDegree := by
  obtain ⟨weightGain, weightC, hweightGain, hweightC, henvelope⟩ :=
    eventually_envelope_power_saving (204800 * C) 6 gain 0 (by linarith) hgain le_rfl
  obtain ⟨weightThreshold, hweightThreshold⟩ := eventually_atTop.mp henvelope
  let eta := min gain weightGain
  let constant := 1 + C + weightC
  let finalThreshold := max parameters.threshold (max threshold (max 3 weightThreshold))
  have heta : 0 < eta := lt_min hgain hweightGain
  have hconstant : 0 < constant := by dsimp only [constant]; linarith
  have hconstantC : C ≤ constant := by dsimp only [constant]; linarith
  have hconstantWeight : weightC ≤ constant := by dsimp only [constant]; linarith
  refine ⟨eta, constant, finalThreshold, heta, hconstant, le_max_left _ _, ?_⟩
  intro X hXfinal twist htwist d hd residue
  letI : NeZero d := ⟨by omega⟩
  have hXthreshold : threshold ≤ X :=
    (le_max_left threshold (max 3 weightThreshold)).trans ((le_max_right _ _).trans hXfinal)
  have hXweight : weightThreshold ≤ X := (le_max_right 3 weightThreshold).trans
    ((le_max_right threshold (max 3 weightThreshold)).trans ((le_max_right _ _).trans hXfinal))
  have hXthree : 3 ≤ X := (le_max_left 3 weightThreshold).trans
    ((le_max_right threshold (max 3 weightThreshold)).trans ((le_max_right _ _).trans hXfinal))
  have hXone : 1 ≤ X := by linarith
  have hXpositive : 0 < X := by linarith
  have hXzero : 0 ≤ X := hXpositive.le
  have hE : 0 ≤ X ^ (-gain) := Real.rpow_nonneg hXzero _
  have hElarge : X ^ (-gain) ≤ X ^ (-eta) :=
    Real.rpow_le_rpow_of_exponent_le hXone (neg_le_neg (min_le_left _ _))
  have hraw := window_progression_estimates_of_twists hdegree sequence hXzero hE
    (zero_le_one.trans hC) (hestimates X hXthreshold) twist htwist d residue
  refine ⟨typeIEstimate_mono_original_parameters hXzero (Real.rpow_nonneg hXzero _)
    le_rfl hE hElarge (zero_le_one.trans hC) hconstantC hraw.1,
    typeIIEstimate_mono_original_parameters hE hElarge hconstantC hraw.2, ?_⟩
  intro interval weight
  have hweights := common_weight_transfer hXthree
    (Real.one_le_rpow hXone parameters.cutoffPower_pos.le)
    (Real.rpow_le_rpow_of_exponent_le hXone parameters.cutoffPower_le)
    (Real.rpow_le_rpow_of_exponent_le hXone (by linarith : (-1 / 4 : ℝ) ≤ -gain))
    (by simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le hXone (neg_nonpos.mpr hgain.le)) hC
    (norm_windowProgressionSequence_le_one X sequence twist (hbounded X) d residue)
    hraw.1 hraw.2
  have henv := hweightThreshold X hXweight
  have hlog : 1 ≤ Real.log X := henv.2.1
  have hlogPositive : 0 < Real.log X := zero_lt_one.trans_le hlog
  have hlogTwo : 1 ≤ Real.log (2 * X) :=
    hlog.trans (Real.log_le_log hXpositive (by linarith))
  have hweighted : ‖weightedIntervalSum
      (windowProgressionSequence X sequence twist d residue) interval weight‖ ≤
      204800 * C * X * X ^ (-gain) * Real.log (2 * X) ^ 6 := by
    by_cases hweight : weight = .unit
    · subst weight
      apply (hweights.1 interval).trans
      have hscale : 0 ≤ C * X * X ^ (-gain) := by positivity
      have hfactor : 1 ≤ (204800 : ℝ) * Real.log (2 * X) ^ 6 := by
        have hpow : (1 : ℝ) ≤ Real.log (2 * X) ^ 6 := one_le_pow₀ hlogTwo
        nlinarith
      have h := mul_le_mul_of_nonneg_left hfactor hscale
      convert h using 1 <;> ring
    · exact hweights.2 weight hweight interval
  have hweightedRoot : ‖weightedIntervalSum
      (windowProgressionSequence X sequence twist d residue) interval weight‖ ≤
      weightC * X ^ (1 - weightGain) / Real.log X := by
    apply hweighted.trans
    have hexp : Real.exp (-gain * Real.log X) = X ^ (-gain) := by
      rw [Real.rpow_def_of_pos hXpositive]
      congr 1
      ring
    have hpow6 : Real.log (2 * X) ^ (6 : ℝ) = Real.log (2 * X) ^ 6 := by
      change Real.log (2 * X) ^ ((6 : ℕ) : ℝ) = _
      exact Real.rpow_natCast (Real.log (2 * X)) 6
    convert henv.2.2 using 1 <;> simp only [hexp, hpow6, add_zero] <;> ring
  have hmain : weightC * X ^ (1 - weightGain) ≤ constant * X ^ (1 - eta) :=
    mul_le_mul hconstantWeight
      (Real.rpow_le_rpow_of_exponent_le hXone
        (sub_le_sub_left (min_le_right gain weightGain) 1))
      (Real.rpow_nonneg hXzero _) hconstant.le
  by_cases hprime : weight = .prime
  · rw [if_pos hprime]
    exact hweightedRoot.trans (div_le_div_of_nonneg_right hmain hlogPositive.le)
  · rw [if_neg hprime, div_one]
    apply hweightedRoot.trans
    apply le_trans _ hmain
    apply (div_le_iff₀ hlogPositive).mpr
    exact le_mul_of_one_le_right (by positivity) hlog

end GelfondSarnak.Transfer
