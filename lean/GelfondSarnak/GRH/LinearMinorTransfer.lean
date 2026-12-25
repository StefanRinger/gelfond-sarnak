import GelfondSarnak.GRH.LinearMinorBudgets
import GelfondSarnak.GRH.PolynomialBase
import GelfondSarnak.Arithmetic.WeightTransfer

/-! # The exact arithmetic transfer for linear minor arcs

Type I is proved here from rational exclusion. The displayed Type-II
premise is the original bilinear estimate, with its coefficient square
norm and actual product cutoff; it is not a weighted-sum conclusion.
-/

set_option autoImplicit false

namespace GelfondSarnak.GRH

noncomputable section

open scoped BigOperators

/-- Paper: a:linear-minor. The proved Type-I bound enters the common
error budget with any larger absolute transfer constant. -/
theorem linear_minor_typeI_common {X R alpha beta C : ℝ}
    (hX : 3 ≤ X) (hR : 1 ≤ R) (hC : 1 ≤ C)
    (minor : ∀ (numerator : ℤ) (modulus : ℕ), 1 ≤ modulus → (modulus : ℝ) ≤ R →
      R < |alpha - (numerator : ℝ) / (modulus : ℝ)| * X) :
    Arithmetic.TypeIEstimate X (R ^ (1 / 16 : ℝ)) (linearMinorError X R) C
      (fun n => e (alpha * (n : ℝ) + beta)) := by
  have hXpos : 0 < X := by linarith
  have hRpos : 0 < R := by linarith
  have hRX : R ≤ X := (linear_minor_scale_lt_half hXpos.le hR minor).le.trans
    (by linarith)
  have hparameters := linear_minor_parameter_bounds hX hR hRX
  have hbase := linear_minor_typeI (beta := beta) hXpos hRpos hparameters.2.2.1 minor
  have herror := linear_minor_inverse_le_error hX hR
  have herror_nonneg : 0 ≤ linearMinorError X R := (inv_nonneg.mpr hRpos.le).trans herror
  intro interval multiplier hm hmU
  have hmpos : (0 : ℝ) < multiplier := by exact_mod_cast hm
  have hquot : 0 ≤ X / (multiplier : ℝ) := by positivity
  calc
    _ ≤ 1 * (X / (multiplier : ℝ)) * R⁻¹ := hbase interval multiplier hm hmU
    _ = (X / (multiplier : ℝ)) * R⁻¹ := by ring
    _ ≤ (X / (multiplier : ℝ)) * linearMinorError X R :=
      mul_le_mul_of_nonneg_left herror hquot
    _ ≤ C * (X / (multiplier : ℝ)) * linearMinorError X R :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hquot hC) herror_nonneg

/-- Paper: a:linear-minor. The real convolution argument transfers the
linear Type-II estimate to both signed weights, with the printed logarithmic
power eight. No GRH premise is involved in this minor-arc argument. -/
theorem linear_minor_signed_interval_of_typeII {X R alpha beta C : ℝ}
    (hX : 3 ≤ X) (hR : 1 ≤ R) (hC : 1 ≤ C)
    (minor : ∀ (numerator : ℤ) (modulus : ℕ), 1 ≤ modulus → (modulus : ℝ) ≤ R →
      R < |alpha - (numerator : ℝ) / (modulus : ℝ)| * X)
    (typeII : Arithmetic.TypeIIEstimate X (R ^ (1 / 16 : ℝ))
      (linearMinorError X R) C (fun n => e (alpha * (n : ℝ) + beta)))
    (interval : Arithmetic.SummationInterval X)
    (weight : Targets.ArithmeticWeight) (hweight : IsSignedWeight weight) :
    ‖∑ n ∈ interval.indices, (weight.value n : ℂ) *
        e (alpha * (n : ℝ) + beta)‖ ≤
      20480 * C * X * Real.log (2 * X) ^ 8 * R ^ (-1 / 32 : ℝ) := by
  have hXone : 1 ≤ X := by linarith
  have hXpos : 0 < X := by linarith
  have hRpos : 0 < R := by linarith
  have hRX : R ≤ X := (linear_minor_scale_lt_half hXpos.le hR minor).le.trans
    (by linarith)
  have hp := linear_minor_parameter_bounds hX hR hRX
  have htypeI := linear_minor_typeI_common (beta := beta) hX hR hC minor
  have hcore : weight = .moebius ∨ weight = .liouville ∨ weight = .vonMangoldt := by
    rcases hweight with hm | hl
    · exact Or.inl hm
    · exact Or.inr (Or.inl hl)
  have h := Arithmetic.core_weight_transfer hX hp.1 hp.2.1 hp.2.2.2 hC
    (fun n => (norm_e _).le) htypeI typeII interval weight hcore
  change ‖∑ n ∈ interval.indices, (weight.value n : ℂ) *
      e (alpha * (n : ℝ) + beta)‖ ≤ _ at h
  have hlog := linear_minor_log_one_le hX
  have hT : 0 ≤ Arithmetic.transferLog X := (by norm_num : (0 : ℝ) ≤ 1).trans
    (Arithmetic.transferLog_one_le hXone)
  have hTpow := pow_le_pow_left₀ hT (Arithmetic.transferLog_le_four_log hXone) 5
  have hscale : 0 ≤ 20 * C * X * linearMinorError X R := by
    unfold linearMinorError
    positivity
  have hlogpowers := pow_le_pow_right₀ hlog (by decide : 7 ≤ 8)
  calc
    _ ≤ 20 * C * X * linearMinorError X R * Arithmetic.transferLog X ^ 5 := h
    _ ≤ 20 * C * X * linearMinorError X R * (4 * Real.log (2 * X)) ^ 5 :=
      mul_le_mul_of_nonneg_left hTpow hscale
    _ = 20480 * C * X * Real.log (2 * X) ^ 7 * R ^ (-1 / 32 : ℝ) := by
      unfold linearMinorError
      ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlogpowers (by positivity)) (by positivity)

/-- Paper: a:linear-minor. The exact local interval convention and every
degree-at-most-one polynomial are compatible with the proved transfer. -/
theorem linear_minor_polynomial_of_typeII {X : ℕ} (hX : 3 ≤ X)
    {R C : ℝ} (hR : 1 ≤ R) (hC : 1 ≤ C)
    (polynomial : Polynomial ℝ) (hdegree : polynomial.natDegree ≤ 1)
    (minor : ∀ (numerator : ℤ) (modulus : ℕ), 1 ≤ modulus → (modulus : ℝ) ≤ R →
      R < |polynomial.coeff 1 - (numerator : ℝ) / (modulus : ℝ)| * (X : ℝ))
    (typeII : Arithmetic.TypeIIEstimate (X : ℝ) (R ^ (1 / 16 : ℝ))
      (linearMinorError X R) C
      (fun n => e (polynomial.coeff 1 * (n : ℝ) + polynomial.coeff 0)))
    (lower upper : ℕ) (hlower : X ≤ lower) (hupper : upper < 2 * X)
    (weight : Targets.ArithmeticWeight) (hweight : IsSignedWeight weight) :
    ‖∑ n ∈ Finset.Icc lower upper, (weight.value n : ℂ) *
        e (polynomial.eval (n : ℝ))‖ ≤
      20480 * C * (X : ℝ) * Real.log (2 * (X : ℝ)) ^ 8 * R ^ (-1 / 32 : ℝ) := by
  let interval : Arithmetic.SummationInterval (X : ℝ) :=
    { indices := Finset.Icc lower upper
      orderConnected := by simpa using (Set.ordConnected_Icc : Set.OrdConnected (Set.Icc lower upper))
      lower := by
        intro n hn
        exact_mod_cast hlower.trans (Finset.mem_Icc.mp hn).1
      upper := by
        intro n hn
        exact_mod_cast (Finset.mem_Icc.mp hn).2.trans_lt hupper }
  have heval (n : ℕ) : polynomial.eval (n : ℝ) =
      polynomial.coeff 1 * (n : ℝ) + polynomial.coeff 0 := by
    conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hdegree]
    simp
  simp_rw [heval]
  exact linear_minor_signed_interval_of_typeII (by exact_mod_cast hX) hR hC minor
    typeII interval weight hweight

end

end GelfondSarnak.GRH
