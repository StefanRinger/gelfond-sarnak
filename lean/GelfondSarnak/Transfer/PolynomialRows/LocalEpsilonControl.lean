module

public import GelfondSarnak.Parameters.Epsilon
public import GelfondSarnak.Transfer.PolynomialRows.ScaleParameters

@[expose] public section

/-! The concrete nonlinear local epsilon can be made smaller than any transfer cap by the
original testPower parameter alone. -/
set_option autoImplicit false
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Targets Parameters

/-- The fixed root contraction exponent is bounded by the original
Weyl scale parameter, before any tree or digit-weight choices. -/
theorem rootGamma_le_kappa (shape : LocalShape) (fixed : LocalFixed shape) :
    rootGamma fixed ≤ fixed.kappa := by
  unfold rootGamma nodeGamma
  simp only [mul_one]
  apply div_le_self (kappa_pos fixed).le
  have hnonneg : (0 : ℝ) ≤ Recurrence.returnExponent 1 shape.degree := Nat.cast_nonneg _
  linarith

/-- The concrete nonlinear epsilon is below the positive internal minimum; no parameter
definition is changed for the transfer. -/
theorem localEpsilon_le_minimumGamma {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) : localEpsilon fixed ≤ minimumGamma fixed := by
  have hd : (1 : ℝ) ≤ shape.degree := by exact_mod_cast (show 1 ≤ shape.degree by omega)
  have he : (1 : ℝ) ≤ leafExponent shape.degree (leafCount fixed) 0 := by
    exact_mod_cast (show 1 ≤ leafExponent shape.degree (leafCount fixed) 0 by
      have h := firstLeafExponent_pos fixed
      exact_mod_cast h)
  have hden : 1 ≤ 100000 * (shape.degree : ℝ) ^ 2 * leafExponent shape.degree (leafCount fixed) 0 := by
    have hsquare : (1 : ℝ) ≤ (shape.degree : ℝ) ^ 2 := one_le_pow₀ hd
    nlinarith
  simp only [localEpsilon, if_neg (show shape.degree ≠ 1 by omega)]
  exact (min_le_left _ _).trans (div_le_self (minimumGamma_pos fixed).le hden)

/-- Paper: b:window-tree, b:sp-pol, b:mb-parameters.
The literal epsilon chosen by the local tree is at most the fixed root
frequency exponent, so polynomial-transfer caps can be imposed by choosing
that original exponent smaller. This is a numerical fact about the parameters. -/
theorem localEpsilon_le_testPower {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) : localEpsilon fixed ≤ fixed.testPower := by
  have hd : (1 : ℝ) ≤ shape.degree := by exact_mod_cast (show 1 ≤ shape.degree by omega)
  have hlambda : fixed.lambdaStar ≤ fixed.testPower := by
    unfold LocalFixed.lambdaStar
    exact div_le_self fixed.testPower_pos.le (by linarith)
  have hkappa : fixed.kappa ≤ fixed.lambdaStar := by
    unfold LocalFixed.kappa
    exact div_le_self (lambdaStar_pos fixed).le (one_le_pow₀ (by norm_num))
  exact (localEpsilon_le_minimumGamma fixed hs).trans
    ((minimumGamma_le_root fixed).trans ((rootGamma_le_kappa shape fixed).trans (hkappa.trans hlambda)))

/-- Any prescribed positive transfer cap is inherited by the fixed local
choice once the root test exponent satisfies that same cap. -/
theorem localEpsilon_le_transfer_cap {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {cap : ℝ} (hcap : fixed.testPower ≤ cap) :
    localEpsilon fixed ≤ cap := (localEpsilon_le_testPower fixed hs).trans hcap

/-- The selected original polynomial slack is a valid explicit cap for
the fixed nonlinear local epsilon. -/
theorem localEpsilon_le_rowOmega {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) (hcap : fixed.testPower ≤ rowOmega shape.degree ^ 4) :
    localEpsilon fixed ≤ rowOmega shape.degree ^ 4 := localEpsilon_le_transfer_cap fixed hs hcap

end
end GelfondSarnak.Transfer.PolynomialRows
