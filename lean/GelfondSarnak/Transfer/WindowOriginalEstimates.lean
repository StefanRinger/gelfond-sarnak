import GelfondSarnak.Transfer.WindowArithmeticConnection
import GelfondSarnak.Transfer.PolynomialArithmeticNorm

/-! # The actual normalized window sources give genuine arithmetic estimates

This is a purely arithmetic implication. The source estimate is supplied
by the separate local-substitution proof; no window-transfer conclusion
is claimed before that input is discharged. Original Type-I multipliers,
Type-II correlations, bad pairs and column squared norms are unchanged.
-/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Targets Arithmetic

/-- Paper: b:thm-window-transfer. The explicit arithmetic gain is
positive, and the common enlarged constant is at least one. -/
theorem window_original_estimate_parameters (parameters : WindowTransferParameters)
    {rho D : ℝ} (hrho : 0 < rho) (hD : 0 ≤ D) :
    0 < min rho parameters.errorPower / 2 ∧
      1 ≤ D + (parameters.constant + 1) := by
  constructor
  · exact div_pos (lt_min hrho parameters.errorPower_pos) (by norm_num)
  · linarith [parameters.constant_ge_one]

/-- Paper: b:sp-trans, b:sp-bil, b:thm-window-transfer. A bound for the actual normalized
translation sources gives the genuine Type-I/II interfaces at their
unchanged original ranges. The bad-pair power and the good-correlation
power enter before the bilinear square root. -/
theorem window_original_estimates_of_translation_bounds
    {q : ℕ} {input : AdmissibleInput} {positions : Finset ℕ}
    {twistDegree familyCount templateCount : ℕ}
    (templates : Fin templateCount → WindowTemplate q input positions twistDegree)
    (family : WindowCellFamily familyCount) (parameters : WindowTransferParameters)
    (sequence : ℝ → ℕ → ℂ)
    (hpreparation : WindowPreparation templates family parameters sequence)
    {X rho D : ℝ} (hX : parameters.threshold ≤ X) (hrho : 0 < rho) (hD : 0 ≤ D)
    (hbounded : ∀ n : ℕ, X ≤ (n : ℝ) → (n : ℝ) < 2 * X → ‖sequence X n‖ ≤ 1)
    (hsource : ∀ (groups first second : ℕ) (twist : Polynomial ℝ) (source : ℂ),
      WindowTranslation templates family parameters X groups first second twist source →
        ‖source‖ ≤ D * X ^ (-rho))
    (twist : Polynomial ℝ) (htwist : twist.natDegree ≤ twistDegree) :
    TypeIEstimate X (X ^ parameters.cutoffPower)
      (X ^ (-(min rho parameters.errorPower / 2)))
      (D + (parameters.constant + 1)) (windowTwistedSequence X sequence twist) ∧
    TypeIIEstimate X (X ^ parameters.cutoffPower)
      (X ^ (-(min rho parameters.errorPower / 2)))
      (D + (parameters.constant + 1)) (windowTwistedSequence X sequence twist) := by
  let gain := min rho parameters.errorPower / 2
  let C := D + (parameters.constant + 1)
  have hXone : 1 ≤ X :=
    (show 1 ≤ parameters.threshold by linarith [parameters.threshold_ge_three]).trans hX
  have hXpos : 0 < X := zero_lt_one.trans_le hXone
  have hmin : 0 < min rho parameters.errorPower := lt_min hrho parameters.errorPower_pos
  have hgain : gain ≤ rho := by
    have h := min_le_left rho parameters.errorPower
    dsimp only [gain]
    linarith
  have hpower : X ^ (-rho) ≤ X ^ (-gain) :=
    Real.rpow_le_rpow_of_exponent_le hXone (neg_le_neg hgain)
  have hpairPower : X ^ (-rho) ≤ (X ^ (-gain)) ^ 2 := by
    rw [← Real.rpow_mul_natCast hXpos.le]
    apply Real.rpow_le_rpow_of_exponent_le hXone
    dsimp only [gain]
    nlinarith [min_le_left rho parameters.errorPower]
  have hbadPower : X ^ (-parameters.errorPower) ≤ (X ^ (-gain)) ^ 2 := by
    rw [← Real.rpow_mul_natCast hXpos.le]
    apply Real.rpow_le_rpow_of_exponent_le hXone
    dsimp only [gain]
    nlinarith [min_le_right rho parameters.errorPower]
  have hDC : D ≤ C := by
    dsimp only [C]
    linarith [parameters.constant_ge_one]
  have hC : 0 ≤ C := hD.trans hDC
  constructor
  · intro interval m hm hmUpper
    obtain ⟨translation⟩ := hpreparation.1 X hX twist htwist interval m hm hmUpper
    have hraw := hsource 1 m m twist _ translation
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hscale : 0 < X / (m : ℝ) := div_pos hXpos hmpos
    have hnormalized :
        ‖((X / (m : ℝ) : ℝ) : ℂ)⁻¹ *
          typeISum (windowTwistedSequence X sequence twist) interval m‖ ≤ D * X ^ (-rho) := by
      simpa only [Complex.ofReal_div, Complex.ofReal_natCast, inv_div] using hraw
    have hnorm := norm_le_original_scale_mul_of_normalized_bound hscale _ hnormalized
    calc
      _ ≤ (X / (m : ℝ)) * (D * X ^ (-rho)) := hnorm
      _ = (D * (X / (m : ℝ))) * X ^ (-rho) := by ring
      _ ≤ (C * (X / (m : ℝ))) * X ^ (-gain) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hDC hscale.le) hpower
          (Real.rpow_nonneg hXpos.le _) (mul_nonneg hC hscale.le)
  · apply typeIIEstimate_of_original_correlation_bounds
      (windowTwistedSequence X sequence twist)
      (Real.rpow_nonneg hXpos.le _) hD
      (show 0 ≤ parameters.constant + 1 by linarith [parameters.constant_ge_one])
      (norm_windowTwistedSequence_le_one X sequence twist hbounded)
    intro interval M Y hM hY hMU hYU hXY hYX
    obtain ⟨bad, _hbadBox, hbad, hgood⟩ :=
      hpreparation.2 X hX interval M Y hM hY hMU hYU hXY hYX
    refine ⟨bad, ?_, ?_⟩
    · calc
        (bad.card : ℝ) ≤ parameters.constant * (M : ℝ) ^ 2 *
            X ^ (-parameters.errorPower) := hbad
        _ ≤ parameters.constant * (M : ℝ) ^ 2 * (X ^ (-gain)) ^ 2 :=
          mul_le_mul_of_nonneg_left hbadPower
            (mul_nonneg (zero_le_one.trans parameters.constant_ge_one) (sq_nonneg _))
        _ ≤ (M : ℝ) ^ 2 * ((parameters.constant + 1) * (X ^ (-gain)) ^ 2) := by
          have h := mul_le_mul_of_nonneg_right
            (show parameters.constant ≤ parameters.constant + 1 by linarith)
            (mul_nonneg (sq_nonneg (M : ℝ)) (sq_nonneg (X ^ (-gain))))
          simpa only [mul_assoc, mul_left_comm, mul_comm] using h
    · intro first hfirst second hsecond hnot
      obtain ⟨translation⟩ := hgood twist htwist first hfirst second hsecond hnot
      have hraw := hsource 2 first second twist _ translation
      have hYpos : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
      have hnormalized :
          ‖((Y : ℝ) : ℂ)⁻¹ * rowCorrelation (Finset.Ico Y (2 * Y))
            (productCutoffKernel (windowTwistedSequence X sequence twist)
              (interval.indices : Set ℕ)) first second‖ ≤ D * X ^ (-rho) := by
        simpa only [Complex.ofReal_natCast] using hraw
      have hnorm := norm_le_original_scale_mul_of_normalized_bound hYpos _ hnormalized
      calc
        _ ≤ (Y : ℝ) * (D * X ^ (-rho)) := hnorm
        _ = (D * Y) * X ^ (-rho) := by ring
        _ ≤ (D * Y) * (X ^ (-gain)) ^ 2 :=
          mul_le_mul_of_nonneg_left hpairPower (mul_nonneg hD hYpos.le)

end GelfondSarnak.Transfer
