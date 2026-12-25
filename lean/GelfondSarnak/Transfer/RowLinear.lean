module

public import GelfondSarnak.Transfer.RowWeyl

@[expose] public section

/-! Linear Fourier modes and the exact original avoidance tests. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer
noncomputable section
open Classical Polynomial

/-- The same row/order list with unit coordinate multipliers. -/
def RowCoordinates.unitMultipliers {ι κ : Type*} (data : RowCoordinates ι κ) : RowCoordinates ι κ :=
  { data with multiplier := fun _ => 1, multiplier_pos := fun _ => by omega }

/-- The unscaled Fourier coefficient belonging to a row and order. -/
def RowCoordinates.rowFrequency {ι κ : Type*} [Fintype ι]
    (data : RowCoordinates ι κ) (frequency : ι → ℤ) (degree : ℕ) (a : κ) : ℤ :=
  data.unitMultipliers.rowCombination frequency degree a

/-- The row frequency retains the individual Fourier cutoff, without a loss
from either coordinate multipliers or the number of coordinates. -/
theorem RowCoordinates.rowFrequency_bound {ι κ : Type*} [Fintype ι]
    (data : RowCoordinates ι κ) (frequency : ι → ℤ) (degree : ℕ) (a : κ)
    {H : ℝ} (hH : 0 ≤ H) (hfrequency : ∀ i, |(frequency i : ℝ)| ≤ H) :
    |(data.rowFrequency frequency degree a : ℝ)| ≤ H := by
  simpa only [RowCoordinates.rowFrequency, RowCoordinates.unitMultipliers, Nat.cast_one, mul_one] using
    data.unitMultipliers.rowCombination_bound frequency degree a hH (by norm_num : (0 : ℝ) ≤ 1)
      hfrequency (fun _ => by simp [RowCoordinates.unitMultipliers])

/-- The actual linear multiplier can be taken outside its row frequency. -/
theorem RowCoordinates.linear_rowCombination {ι κ : Type*} [Fintype ι]
    (data : RowCoordinates ι κ) (frequency : ι → ℤ) (linearMultiplier : κ → ℕ)
    (hlinear : ∀ i, data.order i = 1 → data.multiplier i = linearMultiplier (data.row i))
    (a : κ) :
    data.rowCombination frequency 1 a =
      data.rowFrequency frequency 1 a * (linearMultiplier a : ℤ) := by
  by_cases hex : ∃ i, data.row i = a ∧ data.order i = 1
  · obtain ⟨i, rfl, hi⟩ := hex
    rw [← hi, data.rowCombination_at]
    have he := data.unitMultipliers.rowCombination_at frequency i
    change data.unitMultipliers.rowCombination frequency (data.order i) (data.row i) = frequency i * 1 at he
    rw [RowCoordinates.rowFrequency, he, mul_one, hlinear i hi]
  · rw [data.rowCombination_eq_zero frequency 1 a hex]
    have hunit : ¬∃ i, data.unitMultipliers.row i = a ∧ data.unitMultipliers.order i = 1 := hex
    rw [RowCoordinates.rowFrequency, data.unitMultipliers.rowCombination_eq_zero frequency 1 a hunit, zero_mul]

/-- Paper: b:sp-avoid.
The original shifted linear tests include the zero vector and retain the
Fourier cutoff before multiplication by the original linear coefficients. -/
def LinearRowAvoidance {κ : Type*} [Fintype κ]
    (value : κ → ℝ) (linearMultiplier : κ → ℕ) (bound twist gap : ℝ) : Prop :=
  ∀ f : κ → ℤ, (∀ a, |(f a : ℝ)| ≤ bound) →
    gap ≤ circleNorm (twist + ∑ a, (f a : ℝ) * (linearMultiplier a : ℝ) * value a)

/-- A degree at most one polynomial has the interval geometric bound for its
actual linear coefficient, with its constant term left arbitrary. -/
theorem norm_intervalMean_polynomial_linear {L : ℕ} (hL : 0 < L) (A : ℤ)
    (P : ℝ[X]) (hP : P.natDegree ≤ 1) {gap : ℝ} (hgap : 0 < gap)
    (hcoeff : gap ≤ circleNorm (P.coeff 1)) :
    ‖intervalMean A L (fun n => e (P.eval (n : ℝ)))‖ ≤ 1 / (2 * L * gap) := by
  have he (n : ℤ) : P.eval (n : ℝ) = P.coeff 1 * n + P.coeff 0 := by
    conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hP]
    simp
  simp_rw [he]
  exact norm_intervalMean_linear_le_of_lower hL A _ _ gap hgap hcoeff

/-- Paper: b:sp-adm.
An untwisted nonconstant linear mode is covered by precisely its original
nonzero row combination. -/
theorem RowCoordinates.phasePolynomial_linear {ι κ : Type*} [Fintype ι] [Fintype κ]
    (data : RowCoordinates ι κ) (frequency : ι → ℤ)
    (value : κ → ℝ) (target : ι → ℝ)
    {L : ℕ} (hL : 0 < L) (A : ℤ)
    (hactive : ∀ i, frequency i ≠ 0 → data.order i ≤ 1)
    (hrow : data.rowCombination frequency 1 ≠ 0)
    {H C gap : ℝ} (hH : 0 ≤ H) (hC : 0 ≤ C) (hgap : 0 < gap)
    (hfrequency : ∀ i, |(frequency i : ℝ)| ≤ H)
    (hmultiplier : ∀ i, (data.multiplier i : ℝ) ≤ C)
    (tests : RowNonresonance value (H * C) gap) :
    ‖intervalMean A L (fun n => e ((data.phasePolynomial frequency value target 0).eval (n : ℝ)))‖ ≤
      1 / (2 * L * gap) := by
  apply norm_intervalMean_polynomial_linear hL A _
    (data.phasePolynomial_natDegree frequency value target 0 (by omega) hactive) hgap
  simpa only [data.phasePolynomial_coeff frequency value target 0 (by omega : 1 ≤ 1),
    ite_true, add_zero] using tests (data.rowCombination frequency 1) hrow
    (fun a => data.rowCombination_bound frequency 1 a hH hC hfrequency hmultiplier)

/-- Paper: b:sp-lin, b:sp-avoid.
All twisted linear modes, including the zero weight mode, follow from the
original avoidance tests with their original unscaled frequency cutoff. -/
theorem RowCoordinates.phasePolynomial_twisted_linear {ι κ : Type*} [Fintype ι] [Fintype κ]
    (data : RowCoordinates ι κ) (frequency : ι → ℤ)
    (value : κ → ℝ) (target : ι → ℝ) (linearMultiplier : κ → ℕ)
    (hlinear : ∀ i, data.order i = 1 → data.multiplier i = linearMultiplier (data.row i))
    (twist : ℝ) {L : ℕ} (hL : 0 < L) (A : ℤ)
    (hactive : ∀ i, frequency i ≠ 0 → data.order i ≤ 1)
    {H gap : ℝ} (hH : 0 ≤ H) (hgap : 0 < gap)
    (hfrequency : ∀ i, |(frequency i : ℝ)| ≤ H)
    (tests : LinearRowAvoidance value linearMultiplier H twist gap) :
    ‖intervalMean A L (fun n => e ((data.phasePolynomial frequency value target twist).eval (n : ℝ)))‖ ≤
      1 / (2 * L * gap) := by
  apply norm_intervalMean_polynomial_linear hL A _
    (data.phasePolynomial_natDegree frequency value target twist (by omega) hactive) hgap
  have htest := tests (data.rowFrequency frequency 1)
    (fun a => data.rowFrequency_bound frequency 1 a hH hfrequency)
  rw [data.phasePolynomial_coeff frequency value target twist (by omega : 1 ≤ 1)]
  simp only [ite_true]
  simp_rw [data.linear_rowCombination frequency linearMultiplier hlinear, Int.cast_mul, Int.cast_natCast]
  simpa only [add_comm] using htest

end
end GelfondSarnak.Transfer
