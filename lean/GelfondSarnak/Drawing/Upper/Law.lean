module

public import GelfondSarnak.Differencing.FiniteLaw
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-! # Normalizing nonnegative weights on a finite sample space -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Drawing

open scoped BigOperators

/-- Paper: b:sp-upperdraw, b:sp-lowerdraw. Normalize a nonzero nonnegative weight. -/
def normalizedLaw {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hpos : 0 < ∑ i, w i) : FiniteLaw ι where
  weight i := w i / ∑ j, w j
  nonneg i := div_nonneg (hw i) hpos.le
  total := by rw [← Finset.sum_div]; exact div_self hpos.ne'

/-- Paper: b:sp-upperdraw, b:sp-lowerdraw. Uniform mean of a weight on `[B]`. -/
def weightMean {B : ℕ} (w : Fin B → ℝ) : ℝ := (B : ℝ)⁻¹ * ∑ p, w p

/-- Paper: b:sp-upperdraw, b:sp-lowerdraw. -/
theorem normalizedLaw_weight {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hpos : 0 < ∑ i, w i) (i : ι) :
    (normalizedLaw w hw hpos).weight i = w i / ∑ j, w j := rfl

/-- Paper: b:sp-upperdraw, b:sp-lowerdraw. Normalization preserves the support. -/
theorem normalizedLaw_weight_pos_iff {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hpos : 0 < ∑ i, w i) (i : ι) :
    0 < (normalizedLaw w hw hpos).weight i ↔ 0 < w i := by
  exact div_pos_iff_of_pos_right hpos

/-- Paper: b:sp-upperdraw, b:sp-lowerdraw. -/
theorem normalizedLaw_complex {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hpos : 0 < ∑ i, w i) (f : ι → ℂ) :
    (normalizedLaw w hw hpos).complex f =
      ((∑ i, w i : ℝ) : ℂ)⁻¹ * ∑ i, (w i : ℂ) * f i := by
  simp only [FiniteLaw.complex, normalizedLaw, Complex.ofReal_div, div_eq_mul_inv]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  push_cast
  ring

/-- Paper: b:sp-upperdraw, b:sp-lowerdraw. -/
theorem weightMean_pos_iff {B : ℕ} (hB : 0 < B) (w : Fin B → ℝ) :
    0 < weightMean w ↔ 0 < ∑ p, w p := by
  exact mul_pos_iff_of_pos_left (inv_pos.mpr (by exact_mod_cast hB))

/-- Paper: b:sp-upperdraw, b:sp-lowerdraw. The denominator is `B` times the mean weight. -/
theorem sum_weight_eq {B : ℕ} (hB : 0 < B) (w : Fin B → ℝ) :
    (∑ p, w p) = (B : ℝ) * weightMean w := by
  dsimp [weightMean]
  rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hB.ne'), one_mul]

/-- Paper: b:sp-upperdraw, b:sp-lowerdraw. -/
theorem normalizedLaw_weightMean {B : ℕ} (hB : 0 < B) (w : Fin B → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hpos : 0 < ∑ i, w i) (p : Fin B) :
    (normalizedLaw w hw hpos).weight p = w p / ((B : ℝ) * weightMean w) := by
  rw [normalizedLaw_weight, ← sum_weight_eq hB]

/-- Paper: b:sp-upperdraw, b:sp-lowerdraw. Weighted expectation divided by the mean weight. -/
theorem normalizedLaw_complex_mean {B : ℕ} (hB : 0 < B) (w : Fin B → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hpos : 0 < ∑ i, w i) (f : Fin B → ℂ) :
    (normalizedLaw w hw hpos).complex f =
      (weightMean w : ℂ)⁻¹ *
        ((B : ℂ)⁻¹ * ∑ p, (w p : ℂ) * f p) := by
  rw [normalizedLaw_complex, sum_weight_eq hB w, Complex.ofReal_mul, mul_inv_rev]
  simp only [Complex.ofReal_natCast, mul_assoc]

/-- Paper: b:sp-upperdraw, b:sp-lowerdraw. A mean lower bound transfers a weighted Fourier bound. -/
theorem norm_normalizedLaw_complex_le {B : ℕ} (hB : 0 < B) (w : Fin B → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hpos : 0 < ∑ i, w i) (f : Fin B → ℂ)
    {rho C : ℝ} (hrho : 0 < rho) (hmean : rho ≤ weightMean w)
    (hC : ‖(B : ℂ)⁻¹ * ∑ p, (w p : ℂ) * f p‖ ≤ C) :
    ‖(normalizedLaw w hw hpos).complex f‖ ≤ rho⁻¹ * C := by
  have hmeanpos : 0 < weightMean w := hrho.trans_le hmean
  have hCpos : 0 ≤ C := (norm_nonneg _).trans hC
  rw [normalizedLaw_complex_mean hB, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hmeanpos]
  exact mul_le_mul (inv_anti₀ hrho hmean) hC (norm_nonneg _) (by positivity)

/-- Paper: b:sp-lowerdraw. A weight bounded by one preserves any unweighted event bound up to the
normalizing factor. -/
theorem normalizedLaw_event_le {B : ℕ} (hB : 0 < B) (w : Fin B → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hpos : 0 < ∑ i, w i) (hwone : ∀ i, w i ≤ 1)
    (E : Finset (Fin B)) {rho : ℝ} (hrho : 0 < rho) (hmean : rho ≤ weightMean w) :
    (∑ p ∈ E, (normalizedLaw w hw hpos).weight p) ≤
      ((E.card : ℝ) / B) / rho := by
  have hsum : (∑ p ∈ E, w p) ≤ E.card := by
    calc
      (∑ p ∈ E, w p) ≤ ∑ _p ∈ E, (1 : ℝ) := Finset.sum_le_sum (fun p hp => hwone p)
      _ = E.card := by simp
  simp only [normalizedLaw_weight]
  rw [← Finset.sum_div]
  have hdenom : rho * (B : ℝ) ≤ ∑ p, w p := by
    rw [sum_weight_eq hB w]
    simpa [mul_comm] using mul_le_mul_of_nonneg_right hmean (Nat.cast_nonneg B)
  calc
    (∑ p ∈ E, w p) / (∑ p, w p) ≤ (E.card : ℝ) / (∑ p, w p) :=
      div_le_div_of_nonneg_right hsum hpos.le
    _ ≤ (E.card : ℝ) / (rho * B) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hdenom
    _ = _ := by ring

end GelfondSarnak.Drawing
