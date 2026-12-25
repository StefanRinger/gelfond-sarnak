module

public import GelfondSarnak.Drawing.GeometricSamples
public import GelfondSarnak.Drawing.Upper.Law

@[expose] public section

/-! Fourier control of a normalized window law from its actual finite expansion. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Drawing
noncomputable section
open Classical

/-- The two sampled Fourier factors combine into the exact mixed frequency;
the chosen centre contributes a factor of modulus one. -/
theorem mixed_sample_phase {W : ℕ} (v v₀ : ℝ) (u : UnitAddCircle) (k l : ℤ) (p : Fin W) :
    fourier k (slopeSample v p - u) * fourier l (slopeSample v₀ p) =
      fourier (-k) u * e ((p.val : ℝ) * ((k : ℝ) * v + (l : ℝ) * v₀)) := by
  rw [Fourier.fourier_sub_argument]
  simp only [slopeSample, fourier_real_eq_e]
  rw [mul_right_comm _ (fourier (-k) u), ← e_add, mul_comm (e _)]
  congr 1
  congr 1
  ring

/-- Paper: b:sp-lowerdraw.
A finite Fourier approximation of the actual nonnegative sampling weight,
with coefficient mass at most one, transfers the genuine mixed-frequency bounds. -/
theorem weighted_fourier_from_approximation {W : ℕ} [NeZero W]
    (v v₀ : ℝ) (u : UnitAddCircle) (l : ℤ) (w : Fin W → ℝ)
    (frequencies : Finset ℤ) (coefficient : ℤ → ℂ) (B error : ℝ)
    (hB : 0 ≤ B) (herror : 0 ≤ error)
    (mass : (∑ k ∈ frequencies, ‖coefficient k‖) ≤ 1)
    (approximation : ∀ p : Fin W,
      ‖(w p : ℂ) - ∑ k ∈ frequencies, coefficient k * fourier k (slopeSample v p - u)‖ ≤ error)
    (mixed : ∀ k ∈ frequencies,
      ‖(FiniteLaw.uniform (Fin W)).complex
        (fun p => e ((p.val : ℝ) * ((k : ℝ) * v + (l : ℝ) * v₀)))‖ ≤ B) :
    ‖(FiniteLaw.uniform (Fin W)).complex
      (fun p => (w p : ℂ) * fourier l (slopeSample v₀ p))‖ ≤ B + error := by
  let P := FiniteLaw.uniform (Fin W)
  let approximate : Fin W → ℂ := fun p =>
    (∑ k ∈ frequencies, coefficient k * fourier k (slopeSample v p - u)) *
      fourier l (slopeSample v₀ p)
  have heq : P.complex approximate =
      ∑ k ∈ frequencies, coefficient k * fourier (-k) u *
        P.complex (fun p => e ((p.val : ℝ) * ((k : ℝ) * v + (l : ℝ) * v₀))) := by
    simp only [P, FiniteLaw.complex, approximate, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro p _
    have h := mixed_sample_phase v v₀ u k l p
    calc
      _ = (P.weight p : ℂ) * coefficient k *
          (fourier k (slopeSample v p - u) * fourier l (slopeSample v₀ p)) := by dsimp [P]; ring
      _ = _ := by rw [h]; ring
  have happroximate : ‖P.complex approximate‖ ≤ B := by
    rw [heq]
    calc
      _ ≤ ∑ k ∈ frequencies, ‖coefficient k * fourier (-k) u *
          P.complex (fun p => e ((p.val : ℝ) * ((k : ℝ) * v + (l : ℝ) * v₀)))‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ frequencies, ‖coefficient k‖ * B := by
        apply Finset.sum_le_sum
        intro k hk
        rw [norm_mul, norm_mul]
        have hnorm : ‖fourier (-k) u‖ = 1 := by simp [fourier_apply]
        rw [hnorm, mul_one]
        exact mul_le_mul_of_nonneg_left (mixed k hk) (norm_nonneg _)
      _ = (∑ k ∈ frequencies, ‖coefficient k‖) * B := (Finset.sum_mul _ _ _).symm
      _ ≤ B := mul_le_of_le_one_left hB mass
  have hresidual : ‖P.complex (fun p => (w p : ℂ) * fourier l (slopeSample v₀ p)) -
      P.complex approximate‖ ≤ error := by
    rw [← P.complex_sub]
    apply P.norm_complex_le_const _ error
    intro p
    change ‖(w p : ℂ) * fourier l (slopeSample v₀ p) -
      (∑ k ∈ frequencies, coefficient k * fourier k (slopeSample v p - u)) *
        fourier l (slopeSample v₀ p)‖ ≤ error
    rw [← sub_mul, norm_mul]
    have hnorm : ‖fourier l (slopeSample v₀ p)‖ = 1 := by simp [fourier_apply]
    rw [hnorm, mul_one]
    exact approximation p
  have htriangle := norm_le_insert' (P.complex (fun p => (w p : ℂ) * fourier l (slopeSample v₀ p)))
    (P.complex approximate)
  exact htriangle.trans (add_le_add happroximate hresidual)

/-- Paper: b:sp-lowerdraw.
Normalization divides the actual weighted Fourier estimate by its mean lower bound. -/
theorem normalized_fourier_from_approximation {W : ℕ} [NeZero W]
    (v v₀ : ℝ) (u : UnitAddCircle) (l : ℤ) (w : Fin W → ℝ)
    (hw : ∀ p, 0 ≤ w p) (hpos : 0 < ∑ p, w p)
    (frequencies : Finset ℤ) (coefficient : ℤ → ℂ) (B error ρ : ℝ)
    (hB : 0 ≤ B) (herror : 0 ≤ error) (hρ : 0 < ρ) (hmean : ρ ≤ weightMean w)
    (mass : (∑ k ∈ frequencies, ‖coefficient k‖) ≤ 1)
    (approximation : ∀ p : Fin W,
      ‖(w p : ℂ) - ∑ k ∈ frequencies, coefficient k * fourier k (slopeSample v p - u)‖ ≤ error)
    (mixed : ∀ k ∈ frequencies,
      ‖(FiniteLaw.uniform (Fin W)).complex
        (fun p => e ((p.val : ℝ) * ((k : ℝ) * v + (l : ℝ) * v₀)))‖ ≤ B) :
    ‖(normalizedLaw w hw hpos).complex (fun p => fourier l (slopeSample v₀ p))‖ ≤
      ρ⁻¹ * (B + error) := by
  apply norm_normalizedLaw_complex_le (NeZero.pos W) w hw hpos _ hρ hmean
  have h := weighted_fourier_from_approximation v v₀ u l w frequencies coefficient B error
    hB herror mass approximation mixed
  simpa only [FiniteLaw.uniform_complex, Fintype.card_fin] using h

end
end GelfondSarnak.Drawing
