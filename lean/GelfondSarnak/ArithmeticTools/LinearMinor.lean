import GelfondSarnak.ArithmeticTools.Statements
import GelfondSarnak.PisotNumeration.CTermMinor

/-!
# `a:linear-minor`

Paper: Lemma `a:linear-minor` (`appendices/polynomial-twists.tex`), "The linear minor arcs".

The proof follows the paper: the minor-arc hypothesis gives `R < X/2`
(`GRH.linear_minor_scale_lt_half`), the Type-I estimate with `U = R^{1/16}`
(`GRH.linear_minor_typeI_common`) and the norm form of Type II
(`GRH.linear_minor_typeII`, constant `2048`) with the common error
`E = log²(2X) R^{-1/32}` (`GRH.linearMinorError`). The common weight transfer with an arbitrary
error level (`PisotNumeration.cterm_transfer_bound`, which contains the trivial bound for `E > 1`) gives all
five weights. The additional term `X^{-1/4}` there is absorbed by `R^{-1/32}` since `R ≤ X`.
The constant is absolute: `K = 409600 · 2048 · 128`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.ArithmeticTools

open scoped BigOperators
open GelfondSarnak.Arithmetic

/-- The minor-arc hypothesis of `a:linear-minor` in the form used by `GRH.linear_minor_*`. -/
theorem linearMinor_minor_of_not_exists {X R α : ℝ} (hX : 0 < X)
    (h : ¬ ∃ a b : ℤ, 1 ≤ b ∧ (b : ℝ) ≤ R ∧ |α - (a : ℝ) / (b : ℝ)| ≤ R / X) :
    ∀ (numerator : ℤ) (modulus : ℕ), 1 ≤ modulus → (modulus : ℝ) ≤ R →
      R < |α - (numerator : ℝ) / (modulus : ℝ)| * X := by
  intro numerator modulus hmod hmodR
  by_contra hle
  have hle' : |α - (numerator : ℝ) / (modulus : ℝ)| * X ≤ R := le_of_not_gt hle
  apply h
  refine ⟨numerator, (modulus : ℤ), by exact_mod_cast hmod, by exact_mod_cast hmodR, ?_⟩
  rw [le_div_iff₀ hX]
  exact_mod_cast hle'

/-- Paper: Lemma `a:linear-minor` (`appendices/polynomial-twists.tex`): for `X ≥ 3`,
`R ≥ 2` and `α` with no `a/b`, `1 ≤ b ≤ R`, `|α − a/b| ≤ R/X`, on every interval `I ⊆ [X,2X)`
and for all five weights, `|∑_{n∈I} h(n) e(αn)| ≤ K X log⁸(2X) R^{-1/32}` with the absolute
constant `K = 409600 · 2048 · 128`. -/
theorem linearMinorStatement_holds : LinearMinorStatement := by
  refine ⟨409600 * 2048 * 128, by norm_num, ?_⟩
  intro X hX R hR α hminor interval weight
  have hXpos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have minor := linearMinor_minor_of_not_exists hXpos hminor
  have hRX : R ≤ X :=
    (GRH.linear_minor_scale_lt_half hXpos.le (by linarith) minor).le.trans (by linarith)
  have hT1 := GRH.linear_minor_typeI_common (beta := 0) hX (by linarith)
    (by norm_num : (1 : ℝ) ≤ 2048) minor
  have hT2 := GRH.linear_minor_typeII (beta := 0) hX hR minor
  simp only [add_zero] at hT1 hT2
  have hp := GRH.linear_minor_parameter_bounds hX (by linarith) hRX
  have hE0 : 0 ≤ GRH.linearMinorError X R := by
    unfold GRH.linearMinorError; positivity
  have h := PisotNumeration.cterm_transfer_bound hX hp.1 hp.2.1 hE0 (by norm_num)
    (fun n => (norm_e _).le) hT1 hT2 interval weight
  refine h.trans ?_
  unfold GRH.linearMinorError
  have hlog := GRH.linear_minor_log_one_le hX
  set L := Real.log (2 * X) with hL
  have hRpos : 0 < R := by linarith
  have hρ : 0 ≤ R ^ (-1 / 32 : ℝ) := Real.rpow_nonneg hRpos.le _
  have hXq : X ^ (-1 / 4 : ℝ) ≤ R ^ (-1 / 32 : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (-1 / 4 : ℝ) ≤ -1 / 32)).trans
      (Real.rpow_le_rpow_of_nonpos hRpos hRX (by norm_num))
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hlog
  have hE : L ^ 2 * R ^ (-1 / 32 : ℝ) + X ^ (-1 / 4 : ℝ) ≤ 2 * L ^ 2 * R ^ (-1 / 32 : ℝ) := by
    nlinarith
  have hL6 : (1 + L) ^ 6 ≤ 64 * L ^ 6 := by
    have h1 : 1 + L ≤ 2 * L := by linarith
    have h2 := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 + L) h1 6
    calc (1 + L) ^ 6 ≤ (2 * L) ^ 6 := h2
      _ = 64 * L ^ 6 := by ring
  have hEnn : 0 ≤ L ^ 2 * R ^ (-1 / 32 : ℝ) + X ^ (-1 / 4 : ℝ) := by
    have : 0 ≤ X ^ (-1 / 4 : ℝ) := Real.rpow_nonneg hXpos.le _
    positivity
  have hrpow : R ^ (-(1 / 32 : ℝ)) = R ^ (-1 / 32 : ℝ) := by norm_num
  rw [hrpow]
  calc 409600 * 2048 * X * (L ^ 2 * R ^ (-1 / 32 : ℝ) + X ^ (-1 / 4 : ℝ)) * (1 + L) ^ 6
      ≤ 409600 * 2048 * X * (2 * L ^ 2 * R ^ (-1 / 32 : ℝ)) * (64 * L ^ 6) := by
        gcongr
    _ = 409600 * 2048 * 128 * X * L ^ 8 * R ^ (-1 / 32 : ℝ) := by ring

end GelfondSarnak.ArithmeticTools
