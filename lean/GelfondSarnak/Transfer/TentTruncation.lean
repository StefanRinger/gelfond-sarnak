module

public import GelfondSarnak.Transfer.TentProductMove
public import GelfondSarnak.Fourier.TentTail

@[expose] public section

/-! Simultaneous finite Fourier truncation of the actual normalized tent product. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer
noncomputable section
open Classical

/-- A product of factors in the closed complex unit disc is stable with
respect to the sum of its factorwise errors. -/
theorem norm_product_difference_le_sum {ι : Type*} (s : Finset ι) (a b : ι → ℂ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) :
    ‖(∏ i ∈ s, a i) - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hai := ha i (Finset.mem_insert_self _ _)
    have hbi := hb i (Finset.mem_insert_self _ _)
    have has (j : ι) (hj : j ∈ s) := ha j (Finset.mem_insert_of_mem hj)
    have hbs (j : ι) (hj : j ∈ s) := hb j (Finset.mem_insert_of_mem hj)
    have hind := ih has hbs
    have hbprod : ‖∏ j ∈ s, b j‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) hbs
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    calc
      _ = ‖a i * ((∏ j ∈ s, a j) - ∏ j ∈ s, b j) +
          (a i - b i) * ∏ j ∈ s, b j‖ := by congr 1; ring
      _ ≤ ‖a i‖ * ‖(∏ j ∈ s, a j) - ∏ j ∈ s, b j‖ +
          ‖a i - b i‖ * ‖∏ j ∈ s, b j‖ := by
        simpa only [norm_mul] using (norm_add_le
          (a i * ((∏ j ∈ s, a j) - ∏ j ∈ s, b j)) ((a i - b i) * ∏ j ∈ s, b j))
      _ ≤ 1 * (∑ j ∈ s, ‖a j - b j‖) + ‖a i - b i‖ * 1 :=
        add_le_add (mul_le_mul hai hind (norm_nonneg _) (by norm_num))
          (mul_le_mul_of_nonneg_left hbprod (norm_nonneg _))
      _ = _ := by ring

/-- Nonnegative Fourier coefficients control the actual finite truncation by one. -/
theorem norm_tentPolynomial_le_one {r : ℝ} (hr : 0 < r) (hrhalf : r ≤ 1 / 2)
    (H : ℕ) (x : UnitAddCircle) : ‖Fourier.tentPolynomial r H x‖ ≤ 1 := by
  unfold Fourier.tentPolynomial
  apply (norm_sum_le _ _).trans
  simpa only [Fourier.norm_tent_fourier_term hr] using
    Fourier.sum_tentCoefficient_le_one hr hrhalf (Finset.Icc (-(H : ℤ)) (H : ℤ))

/-- The product of inverse radii is the exact full Fourier-mass budget. -/
def inverseRadiusProduct {ι : Type*} [Fintype ι] (radius : ι → ℝ) : ℝ :=
  ∏ i, (radius i)⁻¹

/-- The simultaneous truncation retains the normalization of every coordinate. -/
def productTentPolynomial {ι : Type*} [Fintype ι] (radius : ι → ℝ)
    (H : ℕ) (x : ι → UnitAddCircle) : ℂ :=
  (inverseRadiusProduct radius : ℂ) * ∏ i, Fourier.tentPolynomial (radius i) H (x i)

/-- The original product weight and the product of unnormalized tents differ
by exactly the inverse-radius product. -/
theorem productTentWeight_factorization {ι : Type*} [Fintype ι]
    (radius : ι → ℝ) (x : ι → UnitAddCircle) :
    (productTentWeight radius x : ℂ) =
      (inverseRadiusProduct radius : ℂ) * ∏ i, (Fourier.circleTent (radius i) (x i) : ℂ) := by
  simp only [productTentWeight, normalizedTent, inverseRadiusProduct,
    Complex.ofReal_prod, Complex.ofReal_div, Complex.ofReal_inv, div_eq_mul_inv, Complex.ofReal_mul]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  ring

/-- Paper: b:sp-bil, b:sp-adm.
Truncating every actual tent has a fully explicit uniform error, retaining
all radii and the complete original normalization. -/
theorem productTentWeight_truncation_error {ι : Type*} [Fintype ι]
    (radius : ι → ℝ) (hr : ∀ i, 0 < radius i) (hrhalf : ∀ i, radius i ≤ 1 / 2)
    (H : ℕ) (hH : 1 ≤ H) (x : ι → UnitAddCircle) :
    ‖(productTentWeight radius x : ℂ) - productTentPolynomial radius H x‖ ≤
      inverseRadiusProduct radius * ∑ i, 2 / (radius i * H) := by
  have hmass : 0 ≤ inverseRadiusProduct radius :=
    Finset.prod_nonneg (fun i _ => inv_nonneg.mpr (hr i).le)
  rw [productTentWeight_factorization, productTentPolynomial, ← mul_sub, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hmass]
  apply mul_le_mul_of_nonneg_left _ hmass
  apply (norm_product_difference_le_sum Finset.univ
    (fun i => (Fourier.circleTent (radius i) (x i) : ℂ))
    (fun i => Fourier.tentPolynomial (radius i) H (x i))
    (fun i _ => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Fourier.circleTent_nonneg _ _)]
      exact Fourier.circleTent_le_one (hr i) _)
    (fun i _ => norm_tentPolynomial_le_one (hr i) (hrhalf i) H _)).trans
  exact Finset.sum_le_sum (fun i _ => Fourier.norm_circleTent_sub_polynomial (hr i) (hrhalf i) H hH _)

/-- Paper: b:sp-bil. A common radius lower bound gives the paper's
uniform tail with no loss depending on individual weight coordinates. -/
theorem productTentWeight_truncation_error_uniform {ι : Type*} [Fintype ι]
    (radius : ι → ℝ) {r : ℝ} (hr : 0 < r) (hrr : ∀ i, r ≤ radius i)
    (hrhalf : ∀ i, radius i ≤ 1 / 2) (H : ℕ) (hH : 1 ≤ H)
    (x : ι → UnitAddCircle) :
    ‖(productTentWeight radius x : ℂ) - productTentPolynomial radius H x‖ ≤
      inverseRadiusProduct radius * ((Fintype.card ι : ℝ) * (2 / (r * H))) := by
  have hpositive (i : ι) : 0 < radius i := hr.trans_le (hrr i)
  have hmass : 0 ≤ inverseRadiusProduct radius :=
    Finset.prod_nonneg (fun i _ => inv_nonneg.mpr (hpositive i).le)
  apply (productTentWeight_truncation_error radius hpositive hrhalf H hH x).trans
  apply mul_le_mul_of_nonneg_left _ hmass
  calc
    _ ≤ ∑ _i : ι, 2 / (r * H) := by
      apply Finset.sum_le_sum
      intro i _
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_right (hrr i) (Nat.cast_nonneg H))
    _ = _ := by simp

end
end GelfondSarnak.Transfer
