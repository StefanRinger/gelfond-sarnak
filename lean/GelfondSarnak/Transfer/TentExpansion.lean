module

public import GelfondSarnak.Transfer.TentTruncation
public import GelfondSarnak.Drawing.GeometricSamples

@[expose] public section

/-! The exact multidimensional finite Fourier expansion and its positive mass. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer
noncomputable section
open Classical

/-- The full Cartesian frequency box retains every listed weight coordinate. -/
def frequencyBox (ι : Type*) [Fintype ι] (H : ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset (fun _ => Finset.Icc (-(H : ℤ)) (H : ℤ))

/-- Membership means the required bound on each individual integer frequency. -/
theorem mem_frequencyBox {ι : Type*} [Fintype ι] (H : ℕ) (k : ι → ℤ) :
    k ∈ frequencyBox ι H ↔ ∀ i, |k i| ≤ (H : ℤ) := by
  simp only [frequencyBox, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

/-- The constant mode is always present, including the empty coordinate list. -/
theorem zero_mem_frequencyBox (ι : Type*) [Fintype ι] (H : ℕ) :
    (0 : ι → ℤ) ∈ frequencyBox ι H := by
  rw [mem_frequencyBox]
  intro i
  simp

/-- The true normalized coefficient of one multi-frequency. -/
def productTentCoefficient {ι : Type*} [Fintype ι] (radius : ι → ℝ) (k : ι → ℤ) : ℝ :=
  ∏ i, Fourier.tentCoefficient (radius i) (k i) / radius i

/-- A multidimensional character evaluated at the actual coordinate vector. -/
def productCirclePhase {ι : Type*} [Fintype ι] (k : ι → ℤ) (x : ι → UnitAddCircle) : ℂ :=
  ∏ i, fourier (k i) (x i)

/-- All the normalized multi-coefficients remain nonnegative. -/
theorem productTentCoefficient_nonneg {ι : Type*} [Fintype ι]
    (radius : ι → ℝ) (hr : ∀ i, 0 < radius i) (k : ι → ℤ) :
    0 ≤ productTentCoefficient radius k :=
  Finset.prod_nonneg (fun i _ => div_nonneg (Fourier.tentCoefficient_nonneg (hr i) _) (hr i).le)

/-- The zero coefficient of the normalized actual weight is exactly one. -/
theorem productTentCoefficient_zero {ι : Type*} [Fintype ι]
    (radius : ι → ℝ) (hr : ∀ i, 0 < radius i) :
    productTentCoefficient radius 0 = 1 := by
  simp [productTentCoefficient, Fourier.tentCoefficient_zero, (hr _).ne']

/-- The zero phase is identically one. -/
theorem productCirclePhase_zero {ι : Type*} [Fintype ι] (x : ι → UnitAddCircle) :
    productCirclePhase 0 x = 1 := by simp [productCirclePhase]

/-- Every multidimensional phase has modulus one. -/
theorem norm_productCirclePhase {ι : Type*} [Fintype ι]
    (k : ι → ℤ) (x : ι → UnitAddCircle) : ‖productCirclePhase k x‖ = 1 := by
  simp [productCirclePhase, norm_prod, fourier_apply]

/-- Paper: b:sp-bil, b:sp-adm.
The true finite product truncation equals its entire multi-frequency expansion. -/
theorem productTentPolynomial_expansion {ι : Type*} [Fintype ι]
    (radius : ι → ℝ) (H : ℕ) (x : ι → UnitAddCircle) :
    productTentPolynomial radius H x =
      ∑ k ∈ frequencyBox ι H, (productTentCoefficient radius k : ℂ) * productCirclePhase k x := by
  unfold productTentPolynomial Fourier.tentPolynomial
  rw [Finset.prod_univ_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [productTentCoefficient, productCirclePhase, inverseRadiusProduct,
    Complex.ofReal_prod, Complex.ofReal_div, Complex.ofReal_inv, div_eq_mul_inv, Complex.ofReal_mul]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  ring

/-- Paper: b:sp-bil.
The full absolute coefficient mass is bounded by the product of inverse radii,
independently of the cutoff, the targets, and the sampled polynomial. -/
theorem sum_productTentCoefficient_le {ι : Type*} [Fintype ι]
    (radius : ι → ℝ) (hr : ∀ i, 0 < radius i) (hrhalf : ∀ i, radius i ≤ 1 / 2) (H : ℕ) :
    (∑ k ∈ frequencyBox ι H, productTentCoefficient radius k) ≤ inverseRadiusProduct radius := by
  unfold frequencyBox productTentCoefficient inverseRadiusProduct
  rw [← Finset.prod_univ_sum (fun _ : ι => Finset.Icc (-(H : ℤ)) (H : ℤ))
    (fun i k => Fourier.tentCoefficient (radius i) k / radius i)]
  apply Finset.prod_le_prod₀
  · intro i _
    exact Finset.sum_nonneg (fun k _ => div_nonneg (Fourier.tentCoefficient_nonneg (hr i) _) (hr i).le)
  · intro i _
    rw [← Finset.sum_div]
    simpa only [one_div] using div_le_div_of_nonneg_right
      (Fourier.sum_tentCoefficient_le_one (hr i) (hrhalf i) (Finset.Icc (-(H : ℤ)) (H : ℤ))) (hr i).le

/-- The circle-product phase is the exact real polynomial character on real lifts. -/
theorem productCirclePhase_real {ι : Type*} [Fintype ι] (k : ι → ℤ) (x : ι → ℝ) :
    productCirclePhase k (fun i => (x i : UnitAddCircle)) = e (∑ i, (k i : ℝ) * x i) := by
  simp only [productCirclePhase, Drawing.fourier_real_eq_e, e_sum]

end
end GelfondSarnak.Transfer
