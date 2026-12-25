module

public import GelfondSarnak.Transfer.PolynomialScaleChecks

@[expose] public section

/-! # Original position bounds and the full top window at the true local scale -/

set_option autoImplicit false

namespace GelfondSarnak.Transfer
noncomputable section
open Filter Parameters TestGeometry Targets

/-- The original lower inner-variable range gives the exact lower local scale. -/
theorem polynomial_local_scale_lower {X Y b zeta : ℝ} (hX : 1 ≤ X)
    (hY : X ^ (b / 2) ≤ Y) (hzeta : 0 ≤ zeta) :
    X ^ (b * zeta / 2) ≤ Y ^ zeta := by
  have hXpos : 0 < X := zero_lt_one.trans_le hX
  calc
    _ = (X ^ (b / 2)) ^ zeta := by rw [← Real.rpow_mul hXpos.le]; congr 1; ring
    _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hXpos.le _) hY hzeta

/-- Paper: b:mb-scalechecks. The fixed leading coefficient and every allowed original position lie
below N^(omega^4), uniformly in the inner range. -/
theorem eventually_polynomial_small_data_scalecheck (A : ℝ) {b zeta omega epsilon : ℝ}
    (hb : 0 < b) (hzeta : 0 < zeta) (homega : 0 < omega)
    (hepsilon : epsilon ≤ b * omega ^ 4 * zeta / 100) :
    ∀ᶠ X : ℝ in atTop, ∀ Y position : ℝ,
      X ^ (b / 2) ≤ Y → position ≤ X ^ epsilon →
        A ≤ (Y ^ zeta) ^ (omega ^ 4) ∧ position ≤ (Y ^ zeta) ^ (omega ^ 4) := by
  have hpower : 0 < b * zeta * omega ^ 4 / 2 := by positivity
  have hexp : epsilon ≤ b * zeta * omega ^ 4 / 2 := by
    have hp := mul_pos (mul_pos hb hzeta) (pow_pos homega 4)
    nlinarith
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_constant_le_rpow hpower A]
    with X hX hAscale
  intro Y position hY hposition
  have hXpos : 0 < X := zero_lt_one.trans_le hX
  have hN := polynomial_local_scale_lower hX hY hzeta.le
  have htarget : X ^ (b * zeta * omega ^ 4 / 2) ≤ (Y ^ zeta) ^ (omega ^ 4) := by
    calc
      _ = (X ^ (b * zeta / 2)) ^ (omega ^ 4) := by rw [← Real.rpow_mul hXpos.le]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hXpos.le _) hN (pow_nonneg homega.le _)
  exact ⟨hAscale.trans htarget,
    hposition.trans ((Real.rpow_le_rpow_of_exponent_le hX hexp).trans htarget)⟩

/-- Paper: b:mb-parameters, b:sp-trans. The paper's literal Lstar gives its stated top-modulus
margin at the original scale. -/
theorem polynomial_window_scalecheck (degree : ℕ) {X Y b zeta : ℝ}
    (hX : 1 ≤ X) (hY : X ^ (b / 2) ≤ Y) (hb : 0 < b) (hzeta : 0 < zeta) :
    X ^ (5 * ((degree : ℝ) + 3)) ≤
      (Y ^ zeta) ^ (10 * ((degree : ℝ) + 3) / (b * zeta)) := by
  have hXpos : 0 < X := zero_lt_one.trans_le hX
  have hN := polynomial_local_scale_lower hX hY hzeta.le
  have hlength : 0 ≤ 10 * ((degree : ℝ) + 3) / (b * zeta) := by positivity
  calc
    _ = (X ^ (b * zeta / 2)) ^ (10 * ((degree : ℝ) + 3) / (b * zeta)) := by
      rw [← Real.rpow_mul hXpos.le]
      congr 1
      field_simp
      ring
    _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hXpos.le _) hN hlength

/-- Paper: b:mb-parameters, b:sp-trans. Every actual rounded top modulus contains the complete
original input margin, without changing either radix floor or the top ceiling. -/
theorem polynomial_actual_top_modulus {shape : LocalShape} (fixed : LocalFixed shape)
    {epsilon X Y b zeta : ℝ} (hX : 1 ≤ X) (hY : X ^ (b / 2) ≤ Y)
    (hb : 0 < b) (hzeta : 0 < zeta)
    (hlength : fixed.windowLength = 10 * ((shape.degree : ℝ) + 3) / (b * zeta))
    (a : Fin shape.baseCount) (hQ : 2 ≤ localBaseRadix fixed epsilon (Y ^ zeta) a) :
    X ^ (5 * ((shape.degree : ℝ) + 3)) ≤
      ((localBaseRadix fixed epsilon (Y ^ zeta) a ^
        localUpperHeight fixed epsilon (Y ^ zeta) a : ℕ) : ℝ) := by
  have hYone : 1 ≤ Y := (Real.one_le_rpow hX (by positivity : 0 ≤ b / 2)).trans hY
  have hNone : 1 ≤ Y ^ zeta := Real.one_le_rpow hYone hzeta.le
  rw [polynomialGrid_upperHeight]
  apply (polynomial_window_scalecheck shape.degree hX hY hb hzeta).trans
  rw [← hlength]
  apply (ceiling_modulus_bounds hQ hNone ?_).1
  rw [hlength]
  positivity

end
end GelfondSarnak.Transfer
