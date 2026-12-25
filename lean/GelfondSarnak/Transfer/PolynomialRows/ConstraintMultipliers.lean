module

public import GelfondSarnak.Transfer.PolynomialRows.IntegralParts

@[expose] public section

/-! The two polynomial-transfer constraint families have genuine positive integer multipliers. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial

/-- Paper: b:sp-avoid. The enlarged denominator `b'`. -/
def constraintDenominator (degree denominator : ℕ) : ℕ := denominator ^ (degree + 2)

/-- The multiplier of the first-order constraint on an original row. -/
def linearConstraintMultiplier (degree denominator order : ℕ) : ℕ :=
  constraintDenominator degree denominator / denominator ^ order

/-- The multiplier of a higher-order constraint on an original row. -/
def higherConstraintMultiplier (degree denominator D M order k : ℕ) : ℕ :=
  (constraintDenominator degree denominator * D) ^ k / (M * denominator ^ order)

/-- The original normalization denominator divides `b'` at every assigned order. -/
theorem linearConstraint_dvd (degree denominator order : ℕ) (horder : order ≤ degree) :
    denominator ^ order ∣ constraintDenominator degree denominator :=
  pow_dvd_pow _ (by omega)

/-- The paper's divisibility `M_b ∣ D₀²` clears all higher constraint denominators. -/
theorem higherConstraint_dvd (degree denominator D M order k : ℕ)
    (horder : order ≤ degree) (hk : 2 ≤ k) (hMD : M ∣ D ^ 2) :
    M * denominator ^ order ∣ (constraintDenominator degree denominator * D) ^ k := by
  have hden : denominator ^ order ∣ constraintDenominator degree denominator ^ k := by
    unfold constraintDenominator
    rw [← pow_mul]
    exact pow_dvd_pow _ (by nlinarith)
  have hM : M ∣ D ^ k := hMD.trans (pow_dvd_pow D hk)
  have hh := mul_dvd_mul hM hden
  simpa only [mul_pow, Nat.mul_comm] using hh

/-- The first coordinate multiplier is a positive integer. -/
theorem linearConstraintMultiplier_pos (degree denominator order : ℕ)
    (hdenominator : 1 ≤ denominator) (horder : order ≤ degree) :
    1 ≤ linearConstraintMultiplier degree denominator order := by
  have hd : 0 < denominator := by omega
  exact Nat.div_pos (Nat.le_of_dvd (by unfold constraintDenominator; positivity)
    (linearConstraint_dvd degree denominator order horder)) (by positivity)

/-- Every higher coordinate multiplier is a positive integer. -/
theorem higherConstraintMultiplier_pos (degree denominator D M order k : ℕ)
    (hdenominator : 1 ≤ denominator) (hD : 1 ≤ D) (hM : 1 ≤ M)
    (horder : order ≤ degree) (hk : 2 ≤ k) (hMD : M ∣ D ^ 2) :
    1 ≤ higherConstraintMultiplier degree denominator D M order k := by
  have hd : 0 < denominator := by omega
  have hDpos : 0 < D := by omega
  have hMpos : 0 < M := by omega
  exact Nat.div_pos (Nat.le_of_dvd (by unfold constraintDenominator; positivity)
    (higherConstraint_dvd degree denominator D M order k horder hk hMD)) (by positivity)

/-- The first multiplier fits the common highest-order coefficient budget. -/
theorem linearConstraintMultiplier_le (degree denominator D order : ℕ)
    (hdegree : 1 ≤ degree) (hdenominator : 1 ≤ denominator) (hD : 1 ≤ D) :
    linearConstraintMultiplier degree denominator order ≤
      (constraintDenominator degree denominator * D) ^ degree := by
  have hb : 1 ≤ constraintDenominator degree denominator := Nat.one_le_pow _ _ (by omega)
  have hbase : 1 ≤ constraintDenominator degree denominator * D := Nat.mul_pos (by omega) (by omega)
  calc
    _ ≤ constraintDenominator degree denominator := Nat.div_le_self _ _
    _ ≤ constraintDenominator degree denominator * D := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (constraintDenominator degree denominator) hD
    _ ≤ (constraintDenominator degree denominator * D) ^ degree := by
      simpa only [pow_one] using Nat.pow_le_pow_right hbase hdegree

/-- Each higher multiplier fits the same common coefficient budget. -/
theorem higherConstraintMultiplier_le (degree denominator D M order k : ℕ)
    (hdenominator : 1 ≤ denominator) (hD : 1 ≤ D) (hk : k ≤ degree) :
    higherConstraintMultiplier degree denominator D M order k ≤
      (constraintDenominator degree denominator * D) ^ degree := by
  have hb : 1 ≤ constraintDenominator degree denominator := Nat.one_le_pow _ _ (by omega)
  have hbase : 1 ≤ constraintDenominator degree denominator * D := Nat.mul_pos (by omega) (by omega)
  exact (Nat.div_le_self _ _).trans (Nat.pow_le_pow_right hbase hk)

/-- The natural first multiplier equals the intended real quotient exactly. -/
theorem linearConstraintMultiplier_cast (degree denominator order : ℕ)
    (hdenominator : 1 ≤ denominator) (horder : order ≤ degree) :
    (linearConstraintMultiplier degree denominator order : ℝ) =
      (constraintDenominator degree denominator : ℝ) / (denominator : ℝ) ^ order := by
  have hd : (denominator : ℝ) ≠ 0 := by exact_mod_cast (show denominator ≠ 0 by omega)
  unfold linearConstraintMultiplier
  rw [Nat.cast_div (linearConstraint_dvd degree denominator order horder) (by positivity), Nat.cast_pow]

/-- The natural higher multiplier equals the intended real quotient exactly. -/
theorem higherConstraintMultiplier_cast (degree denominator D M order k : ℕ)
    (hdenominator : 1 ≤ denominator) (hM : 1 ≤ M)
    (horder : order ≤ degree) (hk : 2 ≤ k) (hMD : M ∣ D ^ 2) :
    (higherConstraintMultiplier degree denominator D M order k : ℝ) =
      ((constraintDenominator degree denominator : ℝ) * D) ^ k /
        ((M : ℝ) * (denominator : ℝ) ^ order) := by
  have hd : (denominator : ℝ) ≠ 0 := by exact_mod_cast (show denominator ≠ 0 by omega)
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  unfold higherConstraintMultiplier
  rw [Nat.cast_div (higherConstraint_dvd degree denominator D M order k horder hk hMD) (by positivity)]
  push_cast
  rfl

end
end GelfondSarnak.Transfer.PolynomialRows
