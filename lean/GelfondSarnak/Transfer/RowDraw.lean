module

public import GelfondSarnak.Transfer.WeightYScales

@[expose] public section

/-! Keep the original uniform row variable and independent auxiliary draw. -/
set_option autoImplicit false
namespace GelfondSarnak.Transfer
noncomputable section
open Classical

/-- The actual weight at `u=1,...,U`, with the auxiliary coordinate retained. -/
def RowCoordinates.drawWeight {ι κ ν : Type*} [Fintype ι]
    (data : RowCoordinates ι κ) (radius : ι → ℝ)
    (value : ℤ → κ → ℝ) (target : ℤ → ι → ℝ) {U : ℕ}
    (n : ℤ) (sample : Fin U × ν) : ℝ :=
  data.weight radius (value n) (target n) (1 + sample.1.val)

/-- Product sampling does not change the original uniform row-variable mean. -/
theorem RowCoordinates.drawWeight_complex {ι κ ν : Type*} [Fintype ι] [Fintype ν]
    (data : RowCoordinates ι κ) (radius : ι → ℝ)
    (value : ℤ → κ → ℝ) (target : ℤ → ι → ℝ) {U : ℕ} [NeZero U]
    (auxiliary : FiniteLaw ν) (n : ℤ) :
    ((FiniteLaw.uniform (Fin U)).prod auxiliary).complex
      (fun sample => (data.drawWeight radius value target n sample : ℂ)) =
        intervalMean 1 U (fun u => (data.weight radius (value n) (target n) u : ℂ)) := by
  rw [FiniteLaw.prod_complex]
  simp only [RowCoordinates.drawWeight, FiniteLaw.complex_const]
  exact (intervalMean_eq_uniform 1 (NeZero.pos U) (fun u => (data.weight radius (value n) (target n) u : ℂ))).symm

/-- The exact absolute mean-one error on the original product sample. -/
theorem RowCoordinates.drawWeight_mean_error {ι κ ν : Type*} [Fintype ι] [Fintype ν]
    (data : RowCoordinates ι κ) (radius : ι → ℝ)
    (value : ℤ → κ → ℝ) (target : ℤ → ι → ℝ) {U : ℕ} [NeZero U]
    (auxiliary : FiniteLaw ν) (n : ℤ) :
    |((FiniteLaw.uniform (Fin U)).prod auxiliary).real
      (data.drawWeight radius value target n) - 1| =
      ‖intervalMean 1 U (fun u => (data.weight radius (value n) (target n) u : ℂ)) - 1‖ := by
  rw [← data.drawWeight_complex radius value target auxiliary n, complex_of_real,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- The coefficient in product telescoping depends only on the allowed
coordinate count, not on the individual list or auxiliary sample. -/
theorem product_move_count_bound {ι : Type*} [Fintype ι] {B : ℕ}
    (hcard : Fintype.card ι ≤ B) :
    (Fintype.card ι : ℝ) * (6 : ℝ) ^ Fintype.card ι ≤ (B : ℝ) * (6 : ℝ) ^ B := by
  exact mul_le_mul (by exact_mod_cast hcard)
    (pow_le_pow_right₀ (by norm_num) hcard) (by positivity) (Nat.cast_nonneg _)

/-- The actual original product-sample weight has the paper's global height bound. -/
theorem RowCoordinates.drawWeight_bounds {ι κ ν : Type*} [Fintype ι]
    (data : RowCoordinates ι κ) {r B : ℕ} (hr : 1 ≤ r) (hB : r + 10 ≤ B)
    (hcard : Fintype.card ι ≤ B) {N : ℝ} (hN : 1 ≤ N) (radius : ι → ℝ)
    (hradius : ∀ i, N ^ (-(weightH r * r : ℕ) : ℝ) ≤ radius i)
    (value : ℤ → κ → ℝ) (target : ℤ → ι → ℝ) {U : ℕ}
    (n : ℤ) (sample : Fin U × ν) :
    0 ≤ data.drawWeight radius value target n sample ∧
      data.drawWeight radius value target n sample ≤ N ^ (weightG r B : ℝ) := by
  have hNpos := zero_lt_one.trans_le hN
  have hrpositive (i : ι) : 0 < radius i := (Real.rpow_pos_of_pos hNpos _).trans_le (hradius i)
  have hbound := productTentWeight_bounds radius hrpositive
    (data.coordinate (value n) (target n) (1 + sample.1.val))
  exact ⟨hbound.1, hbound.2.trans (inverseRadiusProduct_weight_bound hr hB hcard hN radius hradius)⟩

/-- Paper: b:sp-move.
Movement on the union of the two original supports controls the actual
weight by its doubled-radius companion at the original point. -/
theorem RowCoordinates.drawWeight_move {ι κ ν : Type*} [Fintype ι]
    (data : RowCoordinates ι κ) {B : ℕ} (hcard : Fintype.card ι ≤ B)
    (radius : ι → ℝ) (hr : ∀ i, 0 < radius i)
    (value : ℤ → κ → ℝ) (target : ℤ → ι → ℝ) {U : ℕ}
    (n n' : ℤ) (sample : Fin U × ν) {ε : ℝ} (hε : 0 ≤ ε) (hεsmall : ε ≤ 1 / 3)
    (hmove : data.drawWeight radius value target n sample ≠ 0 ∨
        data.drawWeight radius value target n' sample ≠ 0 →
      ∀ i, ‖data.coordinate (value n') (target n') (1 + sample.1.val) i -
        data.coordinate (value n) (target n) (1 + sample.1.val) i‖ ≤ ε * radius i) :
    |data.drawWeight radius value target n' sample - data.drawWeight radius value target n sample| ≤
      (B : ℝ) * (6 : ℝ) ^ B * ε * data.drawWeight (fun i => 2 * radius i) value target n sample := by
  have h := productTentWeight_move radius hr
    (data.coordinate (value n) (target n) (1 + sample.1.val))
    (data.coordinate (value n') (target n') (1 + sample.1.val)) hε hεsmall
    (fun hs i => by simpa only [norm_sub_rev] using hmove hs i)
  rw [abs_sub_comm] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (product_move_count_bound hcard) hε)
  exact (productTentWeight_bounds (fun i => 2 * radius i) (fun i => mul_pos (by norm_num) (hr i)) _).1

end
end GelfondSarnak.Transfer
