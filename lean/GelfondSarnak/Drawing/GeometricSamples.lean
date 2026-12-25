module

public import GelfondSarnak.Drawing.FiniteLawMeasure

@[expose] public section

/-! Fourier bounds and discrepancy for uniform finite slope samples. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak
namespace Drawing
noncomputable section
open Classical

/-- The circle-valued slope sample at an actual integer in `[W]`. -/
def slopeSample {W : ℕ} (v : ℝ) (p : Fin W) : UnitAddCircle :=
  ((p.val : ℝ) * v : ℝ)

/-- The circle Fourier convention agrees with the real additive character. -/
theorem fourier_real_eq_e (k : ℤ) (x : ℝ) :
    fourier k (x : UnitAddCircle) = e ((k : ℝ) * x) := by
  rw [fourier_coe_apply, e_eq_exp]
  congr 1
  push_cast
  ring

/-- The natural-index geometric sum is the same character sum in both conventions. -/
theorem uniform_character_sum_eq {W : ℕ} [NeZero W] (x : ℝ) :
    (FiniteLaw.uniform (Fin W)).complex (fun p => e ((p.val : ℝ) * x)) =
      (W : ℂ)⁻¹ * ∑ p : Fin W, fourier (p.val : ℤ) (x : UnitAddCircle) := by
  rw [FiniteLaw.uniform_complex]
  simp only [Fintype.card_fin, fourier_real_eq_e, Int.cast_natCast]

/-- Paper: b:sp-lowerdraw.
The normalized geometric sum has its explicit bound in terms of the circle norm. -/
theorem uniform_character_bound {W : ℕ} [NeZero W] {x δ : ℝ}
    (hδ : 0 < δ) (hx : δ ≤ circleNorm x) :
    ‖(FiniteLaw.uniform (Fin W)).complex (fun p => e ((p.val : ℝ) * x))‖ ≤
      1 / (2 * (W : ℝ) * δ) := by
  have hW : 0 < (W : ℝ) := by exact_mod_cast NeZero.pos W
  rw [uniform_character_sum_eq, norm_mul, norm_inv, Complex.norm_natCast]
  have hgeo := Fourier.norm_fourier_sum_le_inv W (x : UnitAddCircle) (hδ.trans_le hx)
  calc
    _ ≤ (W : ℝ)⁻¹ * (1 / (2 * circleNorm x)) :=
      mul_le_mul_of_nonneg_left hgeo (by positivity)
    _ ≤ (W : ℝ)⁻¹ * (1 / (2 * δ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hx (by norm_num))
    _ = _ := by ring

/-- Paper: b:sp-lowerdraw.
Every tested Fourier mode of the retained slope has the same geometric bound. -/
theorem uniform_slope_fourier_bound {W : ℕ} [NeZero W] (v : ℝ) (k : ℤ) {δ : ℝ}
    (hδ : 0 < δ) (hmode : δ ≤ circleNorm ((k : ℝ) * v)) :
    ‖(FiniteLaw.uniform (Fin W)).complex (fun p => fourier k (slopeSample v p))‖ ≤
      1 / (2 * (W : ℝ) * δ) := by
  have heq : (fun p : Fin W => fourier k (slopeSample v p)) =
      (fun p => e ((p.val : ℝ) * ((k : ℝ) * v))) := by
    funext p
    rw [slopeSample, fourier_real_eq_e]
    congr 1
    ring
  rw [heq]
  exact uniform_character_bound hδ hmode

/-- Paper: b:sp-lowerdraw.
Uniform slope samples have the exact one-dimensional Fejer discrepancy bound
under their finite nonresonance tests. -/
theorem uniform_slope_discrepancy {W L : ℕ} [NeZero W] (hL : 0 < L)
    (v : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (tests : ∀ k : ℤ, k ≠ 0 → |k| < (L : ℤ) → δ ≤ circleNorm ((k : ℝ) * v))
    (I : ArcSet) :
    |(FiniteLaw.uniform (Fin W)).real (fun p => if slopeSample v p ∈ I.carrier then 1 else 0) - I.length| ≤
      2 / Real.sqrt (L : ℝ) + (L : ℝ) / (2 * (W : ℝ) * δ) := by
  have h := finiteLaw_arc_discrepancy (FiniteLaw.uniform (Fin W)) (slopeSample v)
    hL I (by positivity : 0 ≤ 1 / (2 * (W : ℝ) * δ))
    (fun k hk hkL => uniform_slope_fourier_bound v k hδ (tests k hk hkL))
  simpa only [mul_one_div] using h

end
end Drawing
end GelfondSarnak
