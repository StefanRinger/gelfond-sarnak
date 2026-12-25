module

public import GelfondSarnak.Transfer.PolynomialFixedSelection
public import GelfondSarnak.Transfer.PolynomialRows.HeightBounds

@[expose] public section

/-! # A genuine auxiliary row degree for the multibase constants

The auxiliary degree controls row estimates and the enlarged denominator.
It does not replace the exact degree of the input polynomial in the local window theorem.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Transfer

open Classical Filter Targets TestGeometry Parameters PolynomialRows

/-- An explicit finite auxiliary degree dominating the original degree, the common-modulus exponent,
and the reciprocal target slack. -/
def polynomialAuxiliaryDegree (degree : ℕ) (commonConstant targetSlack : ℝ) : ℕ :=
  degree + ⌈commonConstant⌉₊ + ⌈1 / targetSlack⌉₊ + 1

/-- The common row constant dominates its positive integer degree. -/
theorem degree_le_degreeConstant {r : ℕ} (hr : 1 ≤ r) : (r : ℝ) ≤ degreeConstant r := by
  have hrreal : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hcube : (r : ℝ) ≤ (r : ℝ) ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hrreal (by norm_num : 1 ≤ 3)
  have htwo : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
  unfold degreeConstant
  nlinarith [mul_le_mul_of_nonneg_left htwo (pow_nonneg (zero_le_one.trans hrreal) 3)]

/-- The exact row slack is at most the reciprocal of its positive degree. -/
theorem rowOmega_le_inv_degree {r : ℕ} (hr : 1 ≤ r) : rowOmega r ≤ 1 / (r : ℝ) := by
  have hrreal : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hmargin := rowOmega_degree_margin hr
  have hpos := (rowOmega_bounds hr).1
  apply (le_div_iff₀ hrreal).mpr
  nlinarith

/-- Paper: b:mb-parameters, b:sp-small. A fixed actual auxiliary degree supplies all three required
numerical dominations. -/
theorem polynomialAuxiliaryDegree_bounds (degree : ℕ) (commonConstant : ℝ)
    {targetSlack : ℝ} (hslack : 0 < targetSlack) :
    let r := polynomialAuxiliaryDegree degree commonConstant targetSlack
    degree ≤ r ∧ 1 ≤ r ∧ commonConstant ≤ degreeConstant r ∧ rowOmega r ≤ targetSlack := by
  dsimp only
  let r := polynomialAuxiliaryDegree degree commonConstant targetSlack
  have hr : 1 ≤ r := by dsimp [r, polynomialAuxiliaryDegree]; omega
  have hdegree : degree ≤ r := by dsimp [r, polynomialAuxiliaryDegree]; omega
  have hC : commonConstant ≤ (r : ℝ) := by
    apply (Nat.le_ceil commonConstant).trans
    exact_mod_cast (show ⌈commonConstant⌉₊ ≤ r by dsimp [r, polynomialAuxiliaryDegree]; omega)
  have hreciprocal : 1 / targetSlack ≤ (r : ℝ) := by
    apply (Nat.le_ceil (1 / targetSlack)).trans
    exact_mod_cast (show ⌈1 / targetSlack⌉₊ ≤ r by dsimp [r, polynomialAuxiliaryDegree]; omega)
  refine ⟨hdegree, hr, hC.trans (degree_le_degreeConstant hr), (rowOmega_le_inv_degree hr).trans ?_⟩
  apply (div_le_iff₀ (by exact_mod_cast (show 0 < r by omega) : (0 : ℝ) < r)).mpr
  have hh := (div_le_iff₀ hslack).mp hreciprocal
  nlinarith

/-- The natural row constant and the real geometry constant are exactly the same number. -/
theorem weightC_cast (r : ℕ) : (weightC r : ℝ) = degreeConstant r := by
  simp only [weightC, degreeConstant, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- Paper: b:mb-parameters. The actual multibase data admit a fixed auxiliary degree with their
original prime-proportion slack. -/
theorem polynomial_multibase_auxiliary_degree (shape : LocalShape) (star : Fin shape.baseCount)
    (hs : 2 ≤ shape.degree)
    (hindep : ∀ a, a ≠ star → ¬ MultiplicativelyDependent (shape.base a) (shape.base star))
    {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ shape.base star) :
    let omega := testOmega shape.degree (primeProportion (shape.base star) p) (baseSeparation shape.base star)
    let r := polynomialAuxiliaryDegree shape.degree (modulusConstant shape.baseCount shape.degree) omega
    shape.degree ≤ r ∧ 1 ≤ r ∧ modulusConstant shape.baseCount shape.degree ≤ (weightC r : ℝ) ∧
      rowOmega r ≤ omega := by
  have hlambda := primeProportion_pos (shape.base_ge_two star) hp hpdvd
  have hlambda1 := (primeProportion_bounds (shape.base_ge_two star) p).2
  have hsep := baseSeparation_pos shape.base shape.base_ge_two star hindep
  have homega := (testOmega_bounds hs hlambda hlambda1 hsep).1
  simpa only [weightC_cast] using polynomialAuxiliaryDegree_bounds shape.degree
    (modulusConstant shape.baseCount shape.degree) homega

/-- Paper: b:sp-rows. The original denominator and every signed row coefficient obey the stronger
target fourth-power slack cap. -/
theorem auxiliary_representation_height {κ : Type*} [Fintype κ]
    {rows : κ → Polynomial ℝ} {order : κ → ℕ} {active : Finset κ}
    (representation : RowRepresentation rows order active) {r : ℕ} (hr : 1 ≤ r)
    {N omega : ℝ} (hN : 1 ≤ N) (homega : rowOmega r ≤ omega)
    (hheight : representation.HeightBound (N ^ (rowOmega r ^ 4))) :
    representation.HeightBound (N ^ (omega ^ 4)) := by
  have hpow := pow_le_pow_left₀ (rowOmega_bounds hr).1.le homega 4
  have hscale := Real.rpow_le_rpow_of_exponent_le hN hpow
  exact ⟨hheight.1.trans hscale, fun a v => (hheight.2 a v).trans hscale⟩

/-- Paper: b:sp-avoid. The enlarged denominator is literally b^(r+2), and still satisfies the
original target cubic slack bound. -/
theorem auxiliary_constraintDenominator_bound {r denominator : ℕ} (hr : 1 ≤ r)
    {N omega : ℝ} (hN : 1 ≤ N) (homega : rowOmega r ≤ omega)
    (hdenominator : (denominator : ℝ) ≤ N ^ (rowOmega r ^ 4)) :
    (constraintDenominator r denominator : ℝ) ≤ N ^ (omega ^ 3) := by
  apply (constraintDenominator_bound hr hN hdenominator).trans
  exact Real.rpow_le_rpow_of_exponent_le hN
    (pow_le_pow_left₀ (rowOmega_bounds hr).1.le homega 3)

/-- The exact original common-modulus bound supplies the auxiliary row calculation's step-height
input. -/
theorem auxiliary_step_height {r D : ℕ} {N commonConstant : ℝ} (hN : 1 ≤ N)
    (hcommon : commonConstant ≤ (weightC r : ℝ))
    (hD : (D : ℝ) ≤ N ^ commonConstant) :
    (D : ℝ) ≤ N ^ ((weightC r : ℝ) + 1) := by
  apply hD.trans
  apply Real.rpow_le_rpow_of_exponent_le hN
  linarith

/-- Increasing the auxiliary degree only improves the original coefficient-error exponent; the index
i is unchanged. -/
theorem auxiliary_error_power {s r : ℕ} (hsr : s ≤ r) {Y tau : ℝ}
    (hY : 1 ≤ Y) (htau : 0 ≤ tau) (i : ℕ) :
    Y ^ (-(i : ℝ) - 40 * r * tau) ≤ Y ^ (-(i : ℝ) - 40 * s * tau) := by
  have hsrReal : (s : ℝ) ≤ r := by exact_mod_cast hsr
  apply Real.rpow_le_rpow_of_exponent_le hY
  nlinarith

end GelfondSarnak.Transfer
