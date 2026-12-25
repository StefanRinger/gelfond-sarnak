module

public import GelfondSarnak.Transfer.PolynomialOriginalRanges
public import GelfondSarnak.Transfer.PolynomialTruncation

@[expose] public section

/-! # The original global box supplies every digital polynomial scale cap

All statements in this file are numerical. The factor-four original box
is retained, every finite stage is handled before the varying polynomial,
and the arbitrary coefficient exponent is enlarged only by a fixed
maximum with the degree. No analytic estimate is an input.
-/

set_option autoImplicit false
noncomputable section
open Classical

namespace GelfondSarnak.Transfer
open Polynomial Targets Filter

/-- Paper: b:sp-bil, b:glob-coefficient-uniformity. The original
common lower inner range gives the exact common exponent kappa equals 2/b. -/
theorem polynomial_global_scale_le_inner_power {X Y b : ℝ}
    (hX : 1 ≤ X) (hb : 0 < b) (hY : X ^ (b / 2) ≤ Y) :
    X ≤ Y ^ (2 / b) := by
  have hXpositive : 0 < X := zero_lt_one.trans_le hX
  have hexponent : b / 2 * (2 / b) = (1 : ℝ) := by
    field_simp [ne_of_gt hb] <;> ring
  calc
    X = (X ^ (b / 2)) ^ (2 / b) := by
      rw [← Real.rpow_mul hXpositive.le, hexponent, Real.rpow_one]
    _ ≤ Y ^ (2 / b) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hXpositive.le _) hY (by positivity)

/-- Paper: b:mb-scalechecks, b:glob-coefficient-uniformity. The
original global epsilon cap supplies both the uniform leading-coefficient
cap and the unchanged original position cap at the actual local scale. -/
theorem polynomial_global_small_value_bound {X Y b zeta omega epsilon value : ℝ}
    (hX : 1 ≤ X) (hb : 0 < b) (hzeta : 0 < zeta) (homega : 0 < omega)
    (hY : X ^ (b / 2) ≤ Y)
    (hepsilon : epsilon ≤ b * omega ^ 4 * zeta / 1000)
    (hvalue : value ≤ X ^ epsilon) :
    value ≤ (Y ^ zeta) ^ (omega ^ 4 / 100) ∧
      value ≤ (Y ^ zeta) ^ (omega ^ 4) := by
  have hXpositive : 0 < X := zero_lt_one.trans_le hX
  have hYone : 1 ≤ Y := (Real.one_le_rpow hX (by positivity : 0 ≤ b / 2)).trans hY
  have hNone : 1 ≤ Y ^ zeta := Real.one_le_rpow hYone hzeta.le
  have hNlower := polynomial_local_scale_lower hX hY hzeta.le
  have hproduct : 0 < b * zeta * omega ^ 4 := by positivity
  have hexponent : epsilon ≤ b * zeta * omega ^ 4 / 200 := by
    nlinarith only [hepsilon, hproduct]
  have hleading : value ≤ (Y ^ zeta) ^ (omega ^ 4 / 100) := by
    apply hvalue.trans
    calc
      X ^ epsilon ≤ X ^ (b * zeta * omega ^ 4 / 200) :=
        Real.rpow_le_rpow_of_exponent_le hX hexponent
      _ = (X ^ (b * zeta / 2)) ^ (omega ^ 4 / 100) := by
        rw [← Real.rpow_mul hXpositive.le]
        congr 1
        ring
      _ ≤ (Y ^ zeta) ^ (omega ^ 4 / 100) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hXpositive.le _) hNlower (by positivity)
  refine ⟨hleading, hleading.trans ?_⟩
  apply Real.rpow_le_rpow_of_exponent_le hNone
  have hnonnegative : 0 ≤ omega ^ 4 := pow_nonneg homega.le _
  linarith

/-- Paper: b:glob-coefficient-uniformity. Any original lower
coefficient power is covered by the fixed maximum with the actual degree.
The original leading coefficient is handled separately by its epsilon
cap. All coefficients then lie in the literal common inner-scale box. -/
theorem polynomial_global_coefficient_bounds {degree : ℕ} (hdegree : 1 ≤ degree)
    {X Y b coefficientPower epsilon : ℝ}
    (hX : 1 ≤ X) (hb : 0 < b) (hY : X ^ (b / 2) ≤ Y)
    (hepsilon : epsilon ≤ 1) (P : ℝ[X])
    (hleadingNonnegative : 0 ≤ P.coeff degree)
    (hleading : P.coeff degree ≤ X ^ epsilon)
    (hcoefficients : ∀ i < degree, |P.coeff i| ≤ X ^ coefficientPower) :
    ∀ i ≤ degree, |P.coeff i| ≤
      Y ^ ((2 / b) * max (degree : ℝ) coefficientPower) := by
  let C0 := max (degree : ℝ) coefficientPower
  have hdegreeReal : (1 : ℝ) ≤ degree := by exact_mod_cast hdegree
  have hC0 : 0 ≤ C0 := (Nat.cast_nonneg degree).trans (le_max_left _ _)
  have hYone : 1 ≤ Y := (Real.one_le_rpow hX (by positivity : 0 ≤ b / 2)).trans hY
  have hglobal : ∀ i ≤ degree, |P.coeff i| ≤ X ^ C0 := by
    intro i hi
    rcases lt_or_eq_of_le hi with hlt | rfl
    · exact (hcoefficients i hlt).trans
        (Real.rpow_le_rpow_of_exponent_le hX (le_max_right _ _))
    · rw [abs_of_nonneg hleadingNonnegative]
      exact hleading.trans (Real.rpow_le_rpow_of_exponent_le hX
        ((hepsilon.trans hdegreeReal).trans (le_max_left _ _)))
  exact original_coefficient_scale (zero_le_one.trans hX) (zero_lt_one.trans_le hYone)
    hC0 (polynomial_global_scale_le_inner_power hX hb hY) P hglobal

/-- Paper: b:glob-coefficient-uniformity. The target coefficient class, including every positive
coefficient power below the degree, supplies the same fixed enlarged inner-scale coefficient box. -/
theorem coefficientBounds_global_inner_scale {degree X : ℕ} (hdegree : 1 ≤ degree)
    {Y b leadingLower coefficientPower epsilon : ℝ}
    (hX : 1 ≤ X) (hb : 0 < b) (hY : (X : ℝ) ^ (b / 2) ≤ Y)
    (hleadingLower : 0 < leadingLower) (hepsilon : epsilon ≤ 1)
    (P : ℝ[X]) (hP : CoefficientBounds degree leadingLower coefficientPower epsilon X P) :
    ∀ i ≤ degree, |P.coeff i| ≤
      Y ^ ((2 / b) * max (degree : ℝ) coefficientPower) := by
  have hXreal : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hcoefficient : P.coeff degree = P.leadingCoeff := by
    rw [← hP.1]
    rfl
  apply polynomial_global_coefficient_bounds hdegree hXreal hb hY hepsilon P
  · rw [hcoefficient]
    exact (hleadingLower.trans_le hP.2.1).le
  · rw [hcoefficient]
    exact hP.2.2.1
  · exact hP.2.2.2

/-- Paper: b:sp-bil, a:weight-transfer. The original arithmetic
Type-II box with U equals X^b lies inside the complete factor-four box.
The two factor lengths need not be comparable. -/
theorem typeII_arithmetic_box_original_bounds {X M Y b : ℝ} (hX : 0 < X)
    (hM : X ^ b / 2 < M) (hY : X ^ b / 2 < Y) (hproduct : M * Y < 2 * X) :
    X ^ b / 4 ≤ M ∧ M ≤ 4 * X ^ (1 - b) ∧
      X ^ b / 4 ≤ Y ∧ Y ≤ 4 * X ^ (1 - b) := by
  have hpower : 0 < X ^ b := Real.rpow_pos_of_pos hX _
  have hhalf : 0 < X ^ b / 2 := by positivity
  have hMpositive : 0 < M := hhalf.trans hM
  have hYpositive : 0 < Y := hhalf.trans hY
  have hquotient : (2 * X) / (X ^ b / 2) = 4 * X ^ (1 - b) := by
    rw [Real.rpow_sub hX, Real.rpow_one]
    field_simp [ne_of_gt hpower] <;> ring
  have hMupper : M ≤ 4 * X ^ (1 - b) := by
    rw [← hquotient]
    apply le_of_lt
    apply (lt_div_iff₀ hhalf).mpr
    exact (mul_lt_mul_of_pos_left hY hMpositive).trans hproduct
  have hYupper : Y ≤ 4 * X ^ (1 - b) := by
    rw [← hquotient]
    apply le_of_lt
    apply (lt_div_iff₀ hhalf).mpr
    calc
      Y * (X ^ b / 2) < Y * M := mul_lt_mul_of_pos_left hM hYpositive
      _ = M * Y := mul_comm _ _
      _ < 2 * X := hproduct
  exact ⟨by linarith, hMupper, by linarith, hYupper⟩

/-- Paper: b:sp-bil, b:mb-scalechecks, b:glob-coefficient-uniformity.
One threshold on the original product scale supplies every digital
Type-II size cap throughout the complete original factor-four box.
The whole finite stage family precedes M, Y, the polynomial, all its
coefficients, and every original position. The local upper-test length
and the digital multiplier cap are conclusions of the same original box. -/
theorem eventually_original_typeII_digital_scale_bounds
    {Stage : Type*} [Fintype Stage] {degree : ℕ} (hdegree : 1 ≤ degree)
    (zeta omega : Stage → ℝ) {b C1 epsilon coefficientPower : ℝ}
    (hb : 0 < b) (hC1 : 0 < C1)
    (hzeta : ∀ stage, 0 < zeta stage) (homega : ∀ stage, 0 < omega stage)
    (hstageSmall : ∀ stage, zeta stage ≤ b / (20000 * C1))
    (hepsilon : epsilon ≤ 1) (hepsilonInner : epsilon ≤ b / 2)
    (hepsilonStage : ∀ stage, epsilon ≤ b * omega stage ^ 4 * zeta stage / 1000) :
    ∀ᶠ X : ℝ in atTop, ∀ M Y : ℝ,
      X ^ b / 4 ≤ M → M ≤ 4 * X ^ (1 - b) →
      X ^ b / 4 ≤ Y → Y ≤ 4 * X ^ (1 - b) →
      1 ≤ M ∧ 1 ≤ Y ∧ X ≤ Y ^ (2 / b) ∧ M ≤ Y ^ (2 / b) ∧
      (∀ stage, (Y ^ zeta stage) ^ (5000 * C1) ≤ M) ∧
      (∀ P : ℝ[X], 0 ≤ P.coeff degree → P.coeff degree ≤ X ^ epsilon →
        (∀ i < degree, |P.coeff i| ≤ X ^ coefficientPower) →
        (∀ i ≤ degree, |P.coeff i| ≤
          Y ^ ((2 / b) * max (degree : ℝ) coefficientPower)) ∧
        ∀ stage, P.coeff degree ≤ (Y ^ zeta stage) ^ (omega stage ^ 4 / 100)) ∧
      (∀ position : ℝ, position ≤ X ^ epsilon →
        position ≤ Y ∧ ∀ stage, position ≤ (Y ^ zeta stage) ^ (omega stage ^ 4)) := by
  have hstages := eventually_all.mpr (fun stage : Stage =>
    eventually_original_typeII_scalechecks hb (hzeta stage) hC1 (hstageSmall stage))
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_original_bilinear_ranges hb, hstages]
    with X hX hrange hstages
  intro M Y hMlower hMupper hYlower hYupper
  obtain ⟨hMpureLower, hMpureUpper⟩ := hrange M hMlower hMupper
  obtain ⟨hYpureLower, _hYpureUpper⟩ := hrange Y hYlower hYupper
  have hbaseOne : 1 ≤ X ^ (b / 2) := Real.one_le_rpow hX (by positivity)
  have hMone : 1 ≤ M := hbaseOne.trans hMpureLower
  have hYone : 1 ≤ Y := hbaseOne.trans hYpureLower
  have hXinner := polynomial_global_scale_le_inner_power hX hb hYpureLower
  have hMglobal : M ≤ X := by
    apply hMpureUpper.trans
    have h := Real.rpow_le_rpow_of_exponent_le hX (show 1 - b / 2 ≤ 1 by linarith)
    simpa only [Real.rpow_one] using h
  refine ⟨hMone, hYone, hXinner, hMglobal.trans hXinner, ?_, ?_, ?_⟩
  · intro stage
    exact (hstages stage M Y hMlower hMupper hYlower hYupper).2.2.2.2
  · intro P hleadingNonnegative hleading hcoefficients
    refine ⟨polynomial_global_coefficient_bounds hdegree hX hb hYpureLower hepsilon
      P hleadingNonnegative hleading hcoefficients, ?_⟩
    intro stage
    exact (polynomial_global_small_value_bound hX hb (hzeta stage) (homega stage)
      hYpureLower (hepsilonStage stage) hleading).1
  · intro position hposition
    refine ⟨hposition.trans ((Real.rpow_le_rpow_of_exponent_le hX hepsilonInner).trans hYpureLower), ?_⟩
    intro stage
    exact (polynomial_global_small_value_bound hX hb (hzeta stage) (homega stage)
      hYpureLower (hepsilonStage stage) hposition).2

/-- Paper: b:mb-scalechecks, b:glob-coefficient-uniformity. The
complete original Type-I multiplier range gives the exact separate
multiplier reserve used with a varying leading coefficient. This bound
holds already for X at least one, with Y exactly X/m. -/
theorem polynomial_typeI_multiplier_power_bound {degree : ℕ} (hdegree : 1 ≤ degree)
    {X m b zeta alpha : ℝ} (hX : 1 ≤ X) (hm : 1 ≤ m)
    (hb : b ≤ 1 / 4) (hzeta : 0 < zeta) (halpha : 0 < alpha)
    (hsmall : b ≤ alpha * zeta / (10 ^ 6 * (degree : ℝ)))
    (hmupper : m ≤ X ^ (2 * b)) :
    m ^ degree ≤ ((X / m) ^ zeta) ^ (alpha / 250000) := by
  have hXpositive : 0 < X := zero_lt_one.trans_le hX
  have hdegreePositive : (0 : ℝ) < degree := by
    exact_mod_cast (show 0 < degree by omega)
  have hsmall' := (le_div_iff₀ (by positivity : 0 < 10 ^ 6 * (degree : ℝ))).mp hsmall
  have hexponent : 2 * b * (degree : ℝ) ≤ alpha * zeta / 500000 := by
    nlinarith only [hsmall']
  have hYlower := typeI_inner_scale_lower hX hm hb hmupper
  have hNlower : X ^ (zeta / 2) ≤ (X / m) ^ zeta := by
    calc
      X ^ (zeta / 2) = (X ^ (1 / 2 : ℝ)) ^ zeta := by
        rw [← Real.rpow_mul hXpositive.le]
        congr 1
        ring
      _ ≤ (X / m) ^ zeta :=
        Real.rpow_le_rpow (Real.rpow_nonneg hXpositive.le _) hYlower hzeta.le
  have htarget : X ^ (alpha * zeta / 500000) ≤ ((X / m) ^ zeta) ^ (alpha / 250000) := by
    calc
      X ^ (alpha * zeta / 500000) = (X ^ (zeta / 2)) ^ (alpha / 250000) := by
        rw [← Real.rpow_mul hXpositive.le]
        congr 1
        ring
      _ ≤ ((X / m) ^ zeta) ^ (alpha / 250000) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hXpositive.le _) hNlower (by positivity)
  calc
    m ^ degree ≤ (X ^ (2 * b)) ^ degree :=
      pow_le_pow_left₀ (zero_le_one.trans hm) hmupper _
    _ = X ^ (2 * b * (degree : ℝ)) := Parameters.rpow_nat_power hXpositive.le _ _
    _ ≤ X ^ (alpha * zeta / 500000) := Real.rpow_le_rpow_of_exponent_le hX hexponent
    _ ≤ ((X / m) ^ zeta) ^ (alpha / 250000) := htarget

/-- Paper: b:sp-I, b:mb-scalechecks, b:glob-coefficient-uniformity.
The actual original Type-I range supplies the same digital coefficient,
leading and position caps as Type II, together with the separate exact
multiplier reserve. The inner scale is literally Y equals X/m. Every
numerical cap holds simultaneously over the supplied stage family and
all admissible polynomials and positions, already for X at least one.
The multibase leading-multiplier theorem can combine the two
displayed leading and multiplier bounds without a new analytic premise. -/
theorem original_typeI_digital_scale_bounds
    {Stage : Type*} {degree : ℕ} (hdegree : 1 ≤ degree)
    (zeta omega alpha : Stage → ℝ) {X m b epsilon coefficientPower : ℝ}
    (hX : 1 ≤ X) (hb : 0 < b) (hbSmall : b ≤ 1 / 4)
    (hm : 1 ≤ m) (hmupper : m ≤ X ^ (2 * b))
    (hzeta : ∀ stage, 0 < zeta stage) (homega : ∀ stage, 0 < omega stage)
    (halpha : ∀ stage, 0 < alpha stage)
    (hstageSmall : ∀ stage,
      b ≤ alpha stage * zeta stage / (10 ^ 6 * (degree : ℝ)))
    (hepsilon : epsilon ≤ 1) (hepsilonInner : epsilon ≤ b / 2)
    (hepsilonStage : ∀ stage, epsilon ≤ b * omega stage ^ 4 * zeta stage / 1000) :
    let Y := X / m
    X ^ (1 / 2 : ℝ) ≤ Y ∧ 1 ≤ Y ∧ X ≤ Y ^ (2 / b) ∧ m ≤ Y ^ (2 / b) ∧
      (∀ stage, 1 ≤ Y ^ zeta stage ∧
        m ^ degree ≤ (Y ^ zeta stage) ^ (alpha stage / 250000)) ∧
      (∀ P : ℝ[X], 0 ≤ P.coeff degree → P.coeff degree ≤ X ^ epsilon →
        (∀ i < degree, |P.coeff i| ≤ X ^ coefficientPower) →
        (∀ i ≤ degree, |P.coeff i| ≤
          Y ^ ((2 / b) * max (degree : ℝ) coefficientPower)) ∧
        ∀ stage, P.coeff degree ≤ (Y ^ zeta stage) ^ (omega stage ^ 4 / 100)) ∧
      (∀ position : ℝ, position ≤ X ^ epsilon →
        position ≤ Y ∧ ∀ stage, position ≤ (Y ^ zeta stage) ^ (omega stage ^ 4)) := by
  dsimp only
  have hYlower := typeI_inner_scale_lower hX hm hbSmall hmupper
  have hYcommon := typeI_inner_scale_common_range hX hm hbSmall hmupper
  have hYone : 1 ≤ X / m :=
    (Real.one_le_rpow hX (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans hYlower
  have hXinner := polynomial_global_scale_le_inner_power hX hb hYcommon
  have hmglobal : m ≤ X := by
    apply hmupper.trans
    have h := Real.rpow_le_rpow_of_exponent_le hX (show 2 * b ≤ 1 by linarith)
    simpa only [Real.rpow_one] using h
  refine ⟨hYlower, hYone, hXinner, hmglobal.trans hXinner, ?_, ?_, ?_⟩
  · intro stage
    exact ⟨Real.one_le_rpow hYone (hzeta stage).le,
      polynomial_typeI_multiplier_power_bound hdegree hX hm hbSmall
        (hzeta stage) (halpha stage) (hstageSmall stage) hmupper⟩
  · intro P hleadingNonnegative hleading hcoefficients
    refine ⟨polynomial_global_coefficient_bounds hdegree hX hb hYcommon hepsilon
      P hleadingNonnegative hleading hcoefficients, ?_⟩
    intro stage
    exact (polynomial_global_small_value_bound hX hb (hzeta stage) (homega stage)
      hYcommon (hepsilonStage stage) hleading).1
  · intro position hposition
    refine ⟨hposition.trans ((Real.rpow_le_rpow_of_exponent_le hX hepsilonInner).trans hYcommon), ?_⟩
    intro stage
    exact (polynomial_global_small_value_bound hX hb (hzeta stage) (homega stage)
      hYcommon (hepsilonStage stage) hposition).2

end GelfondSarnak.Transfer
