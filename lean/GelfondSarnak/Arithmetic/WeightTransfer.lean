import GelfondSarnak.Arithmetic.TypeIISum
import GelfondSarnak.Arithmetic.FirstTerms
import GelfondSarnak.Arithmetic.SquareBounds
import GelfondSarnak.Arithmetic.PrimeTransfer

/-! The common five-weight transfer from genuine Type-I and Type-II estimates. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak
namespace Arithmetic
noncomputable section

/-- The simple logarithmic coefficient bound fits the common transfer budget. -/
theorem one_add_log_le_transferLog {X : ℝ} (hX : 1 ≤ X) :
    1 + Real.log (2 * X) ≤ transferLog X := by
  have h := Real.log_le_log (by linarith : 0 < 2 * X) (by linarith : 2 * X ≤ 4 * X)
  unfold transferLog
  linarith

/-- Increasing an integer logarithmic exponent only enlarges the common budget. -/
theorem transferLog_pow_mono {X : ℝ} (hX : 1 ≤ X) {a b : ℕ} (hab : a ≤ b) :
    transferLog X ^ a ≤ transferLog X ^ b :=
  pow_le_pow_right₀ (transferLog_one_le hX) hab

/-- The paper's truncation lies strictly below the original dyadic interval. -/
theorem cutoff_lt_original {X U : ℝ} (hX : 3 ≤ X) (hU : U ≤ X ^ (1 / 4 : ℝ)) : U < X :=
  hU.trans_lt (Real.rpow_lt_self_of_one_lt (by linarith) (by norm_num))

/-- The precise three-term arithmetic identity after multiplication by the original test. -/
theorem interval_weight_decomposition {X U : ℝ} (hUX : U < X)
    (interval : SummationInterval X) (h : ArithmeticFunction ℂ) (f : ℕ → ℂ) :
    (∑ n ∈ interval.indices, h n * f n) =
      (∑ n ∈ interval.indices,
        (lowerPart U (ArithmeticFunction.moebius : ArithmeticFunction ℂ) *
          ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * h)) n * f n) -
      (∑ n ∈ interval.indices,
        ((lowerPart U (ArithmeticFunction.moebius : ArithmeticFunction ℂ) * lowerPart U h) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℂ)) n * f n) +
      (∑ n ∈ interval.indices,
        (upperPart U h * (upperPart U (ArithmeticFunction.moebius : ArithmeticFunction ℂ) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℂ))) n * f n) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  have hidentity := truncated_convolution_identity_apply U h n (hUX.trans_le (interval.lower n hn))
  rw [hidentity]
  rw [mul_comm (upperPart U h)]
  ring

/-- Paper: a:weight-transfer.
The three arithmetic weights are transferred with a uniform explicit constant.
Every analytic hypothesis is an actual Type-I or Type-II estimate. -/
theorem core_weight_transfer {X U E C : ℝ} {f : ℕ → ℂ}
    (hX : 3 ≤ X) (hU : 1 ≤ U) (hUX : U ≤ X ^ (1 / 4 : ℝ))
    (hE : X ^ (-1 / 4 : ℝ) ≤ E) (hC : 1 ≤ C)
    (bounded : ∀ n : ℕ, ‖f n‖ ≤ 1)
    (typeI : TypeIEstimate X U E C f) (typeII : TypeIIEstimate X U E C f)
    (interval : SummationInterval X) (weight : Targets.ArithmeticWeight)
    (core : weight = .moebius ∨ weight = .liouville ∨ weight = .vonMangoldt) :
    ‖weightedIntervalSum f interval weight‖ ≤ 20 * C * X * E * transferLog X ^ 5 := by
  have hXone : 1 ≤ X := by linarith
  have hXpos : 0 < X := by linarith
  have hEnonnegative : 0 ≤ E := (Real.rpow_nonneg hXpos.le _).trans hE
  have hCnonnegative : 0 ≤ C := by linarith
  have hL : 1 ≤ transferLog X := transferLog_one_le hXone
  have hLpos : 0 < transferLog X := by linarith
  have hsimple : 0 ≤ 1 + Real.log (2 * X) := by
    have := Real.log_nonneg (by linarith : 1 ≤ 2 * X)
    linarith
  have hlog := one_add_log_le_transferLog hXone
  have hcutoff := cutoff_lt_original hX hUX
  have hbound (n : ℕ) (hn : (n : ℝ) ≤ 2 * X) :
      ‖complexWeightFunction weight n‖ ≤ transferLog X :=
    (coreWeight_norm_le hXone weight core n hn).trans hlog
  have hfirst : ‖∑ n ∈ interval.indices,
      (lowerPart U (ArithmeticFunction.moebius : ArithmeticFunction ℂ) *
        ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * complexWeightFunction weight)) n * f n‖ ≤
      2 * C * X * E * transferLog X ^ 2 := by
    rcases core with rfl | rfl | rfl
    · rw [firstTerm_moebius_eq_zero hcutoff, norm_zero]
      positivity
    · rw [complexWeightFunction_liouville, zeta_convolve_liouville_complex]
      apply (lowMobius_square_convolution_bound hXone (by linarith) interval f bounded).trans
      apply (square_count_absorbed hXone hUX hE).trans
      have hfactor : 0 ≤ 2 * X * E := by positivity
      have hLsq : 1 ≤ transferLog X ^ 2 := one_le_pow₀ hL
      have hscale : 1 ≤ C * transferLog X ^ 2 := by
        simpa using mul_le_mul hC hLsq zero_le_one hCnonnegative
      nlinarith [mul_le_mul_of_nonneg_left hscale hfactor]
    · apply (firstTerm_mangoldt_bound typeI hXone hU hCnonnegative hEnonnegative interval).trans
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsimple hlog 2) (by positivity)
  have hsecond : ‖∑ n ∈ interval.indices,
      ((lowerPart U (ArithmeticFunction.moebius : ArithmeticFunction ℂ) *
        lowerPart U (complexWeightFunction weight)) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℂ)) n * f n‖ ≤
      C * X * E * transferLog X ^ 3 := by
    have h := typeI_divisorCoefficient_bound typeI hXone hCnonnegative hEnonnegative interval
      (lowerPart U (ArithmeticFunction.moebius : ArithmeticFunction ℂ) *
        lowerPart U (complexWeightFunction weight)) (transferLog X) hLpos.le
      (fun n hn => lowerPart_mul_eq_zero_above U U (by linarith) (by linarith) _ _ n
        (by simpa only [pow_two] using hn))
      (lowMobiusConvolution_norm_le U (transferLog X) hLpos.le (complexWeightFunction weight)
        (fun n hn => hbound n (hn.trans (by linarith))))
    apply h.trans
    have hpow := pow_le_pow_left₀ hsimple hlog 2
    have hmul := mul_le_mul_of_nonneg_left hpow
      (show 0 ≤ C * X * E * transferLog X by positivity)
    convert hmul using 1 <;> ring
  have hthird : ‖∑ n ∈ interval.indices,
      (upperPart U (complexWeightFunction weight) *
        (upperPart U (ArithmeticFunction.moebius : ArithmeticFunction ℂ) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℂ))) n * f n‖ ≤
      16 * C * X * E * transferLog X ^ 5 := by
    have h := typeII_convolution_bound typeII hXone hC hEnonnegative interval
      (upperPart U (complexWeightFunction weight))
      (upperPart U (ArithmeticFunction.moebius : ArithmeticFunction ℂ) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℂ))
      (transferLog X) hLpos
      (fun n hn => upperPart_eq_zero_of_le U _ n hn)
      (fun n hn => upperPart_mul_eq_zero_below U _ _ n hn)
      (fun n hn => (norm_upperPart_le U _ n).trans (hbound n hn))
      (highMobiusConvolution_norm_le U)
    convert h using 1 <;> ring
  have heq : weightedIntervalSum f interval weight =
      ∑ n ∈ interval.indices, complexWeightFunction weight n * f n := rfl
  rw [heq, interval_weight_decomposition hcutoff]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_sub_le _ _) le_rfl).trans
  apply (add_le_add (add_le_add hfirst hsecond) hthird).trans
  have h25 := transferLog_pow_mono hXone (by decide : 2 ≤ 5)
  have h35 := transferLog_pow_mono hXone (by decide : 3 ≤ 5)
  have hbase : 0 ≤ C * X * E := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h25 hbase,
    mul_le_mul_of_nonneg_left h35 hbase, mul_nonneg hbase (pow_nonneg hLpos.le 5)]

/-- The auxiliary logarithm differs from the paper's logarithm only by an absolute factor. -/
theorem transferLog_le_four_log {X : ℝ} (hX : 1 ≤ X) :
    transferLog X ≤ 4 * Real.log (2 * X) := by
  have hXpositive : 0 < X := by linarith
  have hlogtwo := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at hlogtwo
  have hcomparison := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
    (by linarith : 2 ≤ 2 * X)
  unfold transferLog
  rw [show 4 * X = 2 * (2 * X) by ring,
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : 2 * X ≠ 0)]
  linarith

/-- Paper: a:weight-transfer.
The fourth arithmetic weight follows from the uniform Mangoldt estimate,
including the explicit removal of all higher prime powers. -/
theorem prime_weight_transfer {X U E C : ℝ} {f : ℕ → ℂ}
    (hX : 3 ≤ X) (hU : 1 ≤ U) (hUX : U ≤ X ^ (1 / 4 : ℝ))
    (hE : X ^ (-1 / 4 : ℝ) ≤ E) (hC : 1 ≤ C)
    (bounded : ∀ n : ℕ, ‖f n‖ ≤ 1)
    (typeI : TypeIEstimate X U E C f) (typeII : TypeIIEstimate X U E C f)
    (interval : SummationInterval X) :
    ‖weightedIntervalSum f interval .prime‖ ≤ 50 * C * X * E * transferLog X ^ 5 := by
  have hXone : 1 ≤ X := by linarith
  have hEnonnegative : 0 ≤ E := (Real.rpow_nonneg (by linarith : 0 ≤ X) _).trans hE
  have hCnonnegative : 0 ≤ C := by linarith
  have hL : 1 ≤ transferLog X := transferLog_one_le hXone
  have hLnonnegative : 0 ≤ transferLog X := by linarith
  have hlog : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  have hlogL : Real.log (2 * X) ≤ transferLog X := by
    have := one_add_log_le_transferLog hXone
    linarith
  have hsum := prime_bound_of_mangoldt hX (by positivity : 0 ≤ 20 * C * X * E * transferLog X ^ 5)
    f bounded (fun I => core_weight_transfer hX hU hUX hE hC bounded typeI typeII I .vonMangoldt
      (Or.inr (Or.inr rfl))) interval
  have hroot : Real.sqrt (2 * X) ≤ 2 * X * E := by
    have hcut : (1 : ℝ) ≤ X ^ (1 / 4 : ℝ) := Real.one_le_rpow hXone (by norm_num)
    simpa only [one_mul] using square_count_absorbed hXone hcut hE
  have herror : 2 * Real.sqrt (2 * X) * Real.log (2 * X) ≤
      4 * C * X * E * transferLog X ^ 5 := by
    have h15 := transferLog_pow_mono hXone (by decide : 1 ≤ 5)
    simp only [pow_one] at h15
    have hscale : X * E ≤ C * X * E := by
      have h := mul_le_mul_of_nonneg_right hC (show 0 ≤ X * E by positivity)
      nlinarith
    calc
      _ ≤ 4 * X * E * Real.log (2 * X) := by nlinarith [mul_le_mul_of_nonneg_right hroot hlog]
      _ ≤ 4 * C * X * E * Real.log (2 * X) := by nlinarith [mul_le_mul_of_nonneg_right hscale hlog]
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left (hlogL.trans h15) (show 0 ≤ 4 * C * X * E by positivity)
        nlinarith
  have hpositive : 0 ≤ C * X * E * transferLog X ^ 5 := by positivity
  nlinarith

/-- Paper: a:weight-transfer.
The unweighted estimate is exactly Type I at multiplier one, with no logarithmic loss. -/
theorem unit_weight_transfer {X U E C : ℝ} {f : ℕ → ℂ}
    (hX : 1 ≤ X) (hU : 1 ≤ U) (typeI : TypeIEstimate X U E C f)
    (interval : SummationInterval X) :
    ‖weightedIntervalSum f interval .unit‖ ≤ C * X * E := by
  have hUsq : (1 : ℝ) ≤ U ^ 2 := one_le_pow₀ hU
  have h := typeI interval 1 (by decide) (by simpa only [Nat.cast_one] using hUsq)
  have heq : weightedIntervalSum f interval .unit = typeISum f interval 1 := by
    classical
    unfold weightedIntervalSum typeISum
    rw [interval.sum_eq_mask hX]
    apply Finset.sum_congr rfl
    intro n _
    simp only [one_mul]
    by_cases hn : n ∈ interval.indices
    · have hpos := (Finset.mem_Icc.mp (interval.mem_factor_range hX hn)).1
      have hzero : n ≠ 0 := by omega
      simp [hn, Targets.ArithmeticWeight.value, hzero]
    · simp [hn]
  rw [heq]
  simpa only [Nat.cast_one, div_one] using h

/-- The exact five-weight conclusion, with one absolute numerical constant
displayed explicitly instead of the paper's `O_C` notation. -/
def WeightTransferConclusion (X E C : ℝ) (f : ℕ → ℂ) : Prop :=
  (∀ interval : SummationInterval X,
    ‖weightedIntervalSum f interval .unit‖ ≤ C * X * E) ∧
  (∀ weight : Targets.ArithmeticWeight, weight ≠ .unit → ∀ interval : SummationInterval X,
    ‖weightedIntervalSum f interval weight‖ ≤
      204800 * C * X * E * Real.log (2 * X) ^ 6)

/-- Paper: a:weight-transfer.
The full common weight transfer for all five exact arithmetic weights, from
uniform Type-I and Type-II estimates. -/
theorem common_weight_transfer {X U E C : ℝ} {f : ℕ → ℂ}
    (hX : 3 ≤ X) (hU : 1 ≤ U) (hUX : U ≤ X ^ (1 / 4 : ℝ))
    (hE : X ^ (-1 / 4 : ℝ) ≤ E) (_hEupper : E ≤ 1) (hC : 1 ≤ C)
    (bounded : ∀ n : ℕ, ‖f n‖ ≤ 1)
    (typeI : TypeIEstimate X U E C f) (typeII : TypeIIEstimate X U E C f) :
    WeightTransferConclusion X E C f := by
  have hXone : 1 ≤ X := by linarith
  have hEnonnegative : 0 ≤ E := (Real.rpow_nonneg (by linarith : 0 ≤ X) _).trans hE
  have hCnonnegative : 0 ≤ C := by linarith
  have hLnonnegative : 0 ≤ transferLog X := (by linarith : (0 : ℝ) ≤ 1).trans
    (transferLog_one_le hXone)
  refine ⟨unit_weight_transfer hXone hU typeI, ?_⟩
  intro weight hnotunit interval
  have hbase : 0 ≤ C * X * E * transferLog X ^ 5 := by positivity
  have hbound : ‖weightedIntervalSum f interval weight‖ ≤ 50 * C * X * E * transferLog X ^ 5 := by
    cases weight with
    | unit => exact False.elim (hnotunit rfl)
    | prime => exact prime_weight_transfer hX hU hUX hE hC bounded typeI typeII interval
    | vonMangoldt =>
      have h := core_weight_transfer hX hU hUX hE hC bounded typeI typeII interval .vonMangoldt
        (Or.inr (Or.inr rfl))
      nlinarith
    | moebius =>
      have h := core_weight_transfer hX hU hUX hE hC bounded typeI typeII interval .moebius (Or.inl rfl)
      nlinarith
    | liouville =>
      have h := core_weight_transfer hX hU hUX hE hC bounded typeI typeII interval .liouville
        (Or.inr (Or.inl rfl))
      nlinarith
  apply hbound.trans
  have h56 := transferLog_pow_mono hXone (by decide : 5 ≤ 6)
  have h6 := pow_le_pow_left₀ hLnonnegative (transferLog_le_four_log hXone) 6
  have hscale : 0 ≤ 50 * C * X * E := by positivity
  have h := mul_le_mul_of_nonneg_left (h56.trans h6) hscale
  convert h using 1 <;> ring

end
end Arithmetic
end GelfondSarnak
