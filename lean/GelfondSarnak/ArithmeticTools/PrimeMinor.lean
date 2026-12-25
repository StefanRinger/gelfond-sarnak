import GelfondSarnak.ArithmeticTools.LinearMinor

/-!
# `a:classical-prime-minor-leading`

Paper: Lemma `a:classical-prime-minor-leading` (`appendices/tools.tex`), "Polynomial phases
at primes away from small denominators", with the printed exponent
`c_s = (16 s² 2^{2s+1})⁻¹` (`GRH.polynomialMinorExponent_eq`).

* `R ≥ 2`: the hypothesis gives `R < X^s` (`GRH.higher_minor_cutoff_lt_scale`, "by rounding
  `α` to an integer"), the Type-I estimate and the norm form of Type II with `U = R^β`,
  `β = 1/(16s²)`, `E = L^{4s²} R^{-2c_s}` (`GRH.higher_minor_typeI_common`,
  `GRH.higher_minor_typeII_common`, constant `GRH.higherMinorTransferConstant s`), and all
  parameter conditions (`GRH.higher_minor_parameter_bounds`). The common transfer with an
  arbitrary error (`PisotNumeration.cterm_transfer_bound`) covers all five weights and `E ≥ 1`.
* `1 ≤ R < 2`: the trivial bound, since `R^{-c_s} ≥ 1/2`.

The constants are `K = 409600 · 128 · GRH.higherMinorTransferConstant s` and
`C_s = 4s² + 6`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.ArithmeticTools

open scoped BigOperators
open GelfondSarnak.Arithmetic

/-- For `1 ≤ R < 2` and `c ≤ 1`, `R^{-c} ≥ 1/2`. -/
theorem rpow_neg_ge_half_of_lt_two {R c : ℝ} (hR : 1 ≤ R) (hR2 : R < 2) (hc1 : c ≤ 1) : 1 / 2 ≤ R ^ (-c) := by
  have hRpos : 0 < R := by linarith
  rw [Real.rpow_neg hRpos.le]
  have hRc : R ^ c ≤ R := by
    calc R ^ c ≤ R ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR hc1
      _ = R := Real.rpow_one R
  have hRcpos : 0 < R ^ c := Real.rpow_pos_of_pos hRpos c
  rw [le_inv_comm₀ (by norm_num) hRcpos]
  linarith

/-- Paper: Lemma `a:classical-prime-minor-leading` (`appendices/tools.tex`): for fixed
`s ≥ 2`, `X ≥ 3`, `R ≥ 1` and a real polynomial `f` of degree `≤ s` whose coefficient `α` of
`x^s` has no `a/b` with `1 ≤ b ≤ R`, `|α − a/b| ≤ R X^{-s}`, on every interval `I ⊆ [X,2X)` and
for all five weights `|∑_{n∈I} h(n) e(f(n))| ≤ K X log^{C_s}(2X) R^{-c_s}`, with
`c_s = (16 s² 2^{2s+1})⁻¹`, `C_s = 4s² + 6` and `K` depending only on `s`. -/
theorem classicalPrimeMinorLeadingStatement_holds : ClassicalPrimeMinorLeadingStatement := by
  intro s hs
  set Cst := GRH.higherMinorTransferConstant s with hCst_def
  have hCst := GRH.higherMinorTransferConstant_ge_one s
  refine ⟨409600 * 128 * Cst, 4 * s ^ 2 + 6, by positivity, ?_⟩
  intro X hX R hR f hf hminor interval weight
  have hXpos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hlog := GRH.linear_minor_log_one_le hX
  set L := Real.log (2 * X) with hL
  have hγeq := GRH.polynomialMinorExponent_eq s
  set γ := GRH.polynomialMinorExponent s with hγ_def
  rw [← hγeq]
  have hγpos : 0 < γ := GRH.polynomialMinorExponent_pos s (by omega)
  have hγle : γ ≤ 1 := by
    have h2 := GRH.higher_minor_twice_exponent_le_beta s
    have hβ : GRH.higherTypeIBeta s ≤ 1 := by
      unfold GRH.higherTypeIBeta
      have : (1 : ℝ) ≤ 16 * (s : ℝ) ^ 2 := by
        have : (2 : ℝ) ≤ s := by exact_mod_cast hs
        nlinarith
      rw [div_le_one (by positivity)]
      exact this
    linarith
  have hLpow : 1 ≤ L ^ (4 * s ^ 2 + 6) := one_le_pow₀ hlog
  rcases lt_or_ge R 2 with hR2 | hR2
  · -- `1 ≤ R < 2`: the trivial bound
    have htriv := PisotNumeration.cterm_trivial_sum hX1 (fun n => e (f.eval (n : ℝ)))
      (fun n => (norm_e _).le) interval weight
    refine htriv.trans ?_
    have hhalf := rpow_neg_ge_half_of_lt_two hR hR2 hγle
    have hLL : L ≤ L ^ (4 * s ^ 2 + 6) := by
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ (4 * s ^ 2 + 6) := pow_le_pow_right₀ hlog (by omega)
    have hK : (8 : ℝ) ≤ 409600 * 128 * Cst := by nlinarith
    have hρ : 0 ≤ R ^ (-γ) := Real.rpow_nonneg (by linarith) _
    calc 2 * X * (1 + L) ≤ 4 * X * L := by nlinarith
      _ ≤ 8 * X * L * R ^ (-γ) := by nlinarith [mul_pos hXpos (by linarith : (0 : ℝ) < L)]
      _ ≤ 409600 * 128 * Cst * X * L ^ (4 * s ^ 2 + 6) * R ^ (-γ) := by
        have h1 : 0 ≤ X * R ^ (-γ) := by positivity
        have h2 : 8 * L ≤ 409600 * 128 * Cst * L ^ (4 * s ^ 2 + 6) := by
          have := mul_le_mul hK hLL (by linarith) (by positivity)
          linarith
        nlinarith
  · -- `R ≥ 2`
    have minor := linearMinor_minor_of_not_exists (pow_pos hXpos s) hminor
    have hRX : R < X ^ s := GRH.higher_minor_cutoff_lt_scale s hXpos.le hR minor
    have hp := GRH.higher_minor_parameter_bounds s (by omega) hX hR hRX.le
    have hT1 := GRH.higher_minor_typeI_common s hs hX hR2
      (le_max_left (GRH.higherTypeIConstant s) (GRH.higherTypeIINormConstant s ^ 2)) f hf minor
    have hT2 := GRH.higher_minor_typeII_common s hs hX hR2
      (le_max_right (GRH.higherTypeIConstant s) (GRH.higherTypeIINormConstant s ^ 2)) f hf minor
    have hE0 : 0 ≤ GRH.higherMinorError s X R := GRH.higherMinorError_nonneg s hX hR
    have h := PisotNumeration.cterm_transfer_bound hX hp.1 hp.2.1 hE0 hCst
      (fun n => (norm_e _).le) hT1 hT2 interval weight
    refine h.trans ?_
    have hRpos : 0 < R := by linarith
    -- `X^{-1/4} ≤ R^{-2γ} ≤ R^{-γ}`
    have hXq : X ^ (-1 / 4 : ℝ) ≤ R ^ (-γ) := by
      have hgammaScale : 2 * (s : ℝ) * γ ≤ 1 / 4 := by
        have hd : (0 : ℝ) ≤ s := Nat.cast_nonneg s
        have h := mul_le_mul_of_nonneg_left (GRH.higher_minor_twice_exponent_le_beta s) hd
        have h2 := GRH.higherTypeIBeta_scale_budget s (by omega)
        have hβ : 0 ≤ GRH.higherTypeIBeta s := by unfold GRH.higherTypeIBeta; positivity
        nlinarith
      calc X ^ (-1 / 4 : ℝ) ≤ X ^ ((s : ℝ) * (-2 * γ)) :=
            Real.rpow_le_rpow_of_exponent_le hX1 (by nlinarith)
        _ = (X ^ s) ^ (-2 * γ) := Real.rpow_natCast_mul hXpos.le s (-2 * γ)
        _ ≤ R ^ (-2 * γ) := Real.rpow_le_rpow_of_nonpos hRpos hRX.le (by nlinarith)
        _ ≤ R ^ (-γ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hR2γ : R ^ (-2 * γ) ≤ R ^ (-γ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hρ : 0 ≤ R ^ (-γ) := Real.rpow_nonneg hRpos.le _
    have hL4 : 1 ≤ L ^ (4 * s ^ 2) := one_le_pow₀ hlog
    have hE : GRH.higherMinorError s X R + X ^ (-1 / 4 : ℝ) ≤
        2 * L ^ (4 * s ^ 2) * R ^ (-γ) := by
      unfold GRH.higherMinorError
      rw [← hL]
      have := mul_le_mul_of_nonneg_left hR2γ (by positivity : (0 : ℝ) ≤ L ^ (4 * s ^ 2))
      nlinarith
    have hL6 : (1 + L) ^ 6 ≤ 64 * L ^ 6 := by
      have h1 : 1 + L ≤ 2 * L := by linarith
      have h2 := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 + L) h1 6
      calc (1 + L) ^ 6 ≤ (2 * L) ^ 6 := h2
        _ = 64 * L ^ 6 := by ring
    have hEnn : 0 ≤ GRH.higherMinorError s X R + X ^ (-1 / 4 : ℝ) := by
      have : 0 ≤ X ^ (-1 / 4 : ℝ) := Real.rpow_nonneg hXpos.le _
      positivity
    calc 409600 * Cst * X * (GRH.higherMinorError s X R + X ^ (-1 / 4 : ℝ)) * (1 + L) ^ 6
        ≤ 409600 * Cst * X * (2 * L ^ (4 * s ^ 2) * R ^ (-γ)) * (64 * L ^ 6) := by
          gcongr
      _ = 409600 * 128 * Cst * X * L ^ (4 * s ^ 2 + 6) * R ^ (-γ) := by ring

end GelfondSarnak.ArithmeticTools
