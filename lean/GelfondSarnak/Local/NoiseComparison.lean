module

public import GelfondSarnak.Local.CubeNorm

@[expose] public section

/-! # The complete independent-draw to Haar-cube comparison -/

set_option autoImplicit false
noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators

namespace GelfondSarnak.Local

/-- Paper: lower elimination in b:local-window.
Adding actual uniform arc noise changes a fixed cube norm by its linear boundary budget. -/
theorem circleCubeNorm_le_noised_average {a s : ℕ} {Q : ℕ} (hQ : 0 < Q) (q : ℕ)
    (w : Fin s → ℕ → ℝ) (c : Fin s → ℝ) (z : Fin a → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) :
    circleCubeNorm q Q w c (fun i => (z i : UnitAddCircle)) ≤
      (∫ y : Fin a → UnitAddCircle,
        Probability.jointNoiseKernel (fun _ => initialNoiseArc δ hδ.le hδone) y *
          circleCubeNorm q Q w c (fun i => y i + (z i : UnitAddCircle))) +
            4 * (Q : ℝ) * s * 2 ^ a * a * δ := by
  let I : Fin a → CircleArc := fun _ => initialNoiseArc δ hδ.le hδone
  let K := Probability.jointNoiseKernel I
  let f := circleCubeNorm (a := a) q Q w c
  let b : Fin a → UnitAddCircle := fun i => (z i : UnitAddCircle)
  let E : ℝ := 4 * (Q : ℝ) * s * 2 ^ a * a * δ
  have hK := Probability.integrable_jointNoiseKernel I
  have hmean : (∫ y, K y) = 1 := Probability.integral_jointNoiseKernel I (fun _ => hδ)
  have hF : Integrable (fun y => K y * f (y + b)) :=
    Probability.integrable_density_mul_test K _ hK (Probability.jointNoiseKernel_nonneg I)
      ((measurable_circleCubeNorm q Q w c).comp (measurable_id.add_const b))
      (fun y => circleCubeNorm_nonneg q Q w c (y + b))
      (fun y => circleCubeNorm_le_one q Q w c (y + b))
  have hpoint (y : Fin a → UnitAddCircle) : K y * f b ≤ K y * f (y + b) + K y * E := by
    by_cases hy : K y = 0
    · simp only [hy, zero_mul, add_zero, le_refl]
    · have hsmall := joint_initial_noise_support hδ.le hδone y hy
      have h := circleCubeNorm_add_noise_le hQ q w c z y hδ.le hsmall
      have hh := mul_le_mul_of_nonneg_left h (Probability.jointNoiseKernel_nonneg I y)
      change Probability.jointNoiseKernel I y * circleCubeNorm q Q w c (fun i => (z i : UnitAddCircle)) ≤
        Probability.jointNoiseKernel I y * circleCubeNorm q Q w c (fun i => y i + (z i : UnitAddCircle)) +
          Probability.jointNoiseKernel I y * (4 * (Q : ℝ) * s * 2 ^ a * a * δ)
      simpa only [mul_add] using hh
  calc
    f b = ∫ y, K y * f b := by rw [integral_mul_const, hmean, one_mul]
    _ ≤ ∫ y, (K y * f (y + b) + K y * E) :=
      integral_mono (hK.mul_const _) (hF.add (hK.mul_const E)) hpoint
    _ = _ := by
      rw [integral_add hF (hK.mul_const E), integral_mul_const, hmean, one_mul]
      rfl

/-- Paper: lower elimination in b:local-window.
The original independent draw laws are bounded by the actual Haar cube correlation,
with one density factor per direction and one linear boundary error. -/
theorem independent_cubeNorm_le_haar {ι : Type*} [Fintype ι] {a s : ℕ} {Q : ℕ}
    (hQ : 0 < Q) (q : ℕ) (w : Fin s → ℕ → ℝ) (c : Fin s → ℝ)
    (p : Fin a → FiniteLaw ι) (u : Fin a → ι → ℝ)
    {δ B : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1)
    (hbound : ∀ j, ∀ A : ArcSet, A.length = δ →
      (p j).real (fun i => if (u j i : UnitAddCircle) ∈ A.carrier then 1 else 0) ≤ B) :
    (FiniteLaw.independent p).real (fun v => circleCubeNorm q Q w c
      (fun j => (u j (v j) : UnitAddCircle))) ≤
        (B / δ) ^ a * haarWindowCorrelation (volume : Measure UnitAddCircle)
          (AddMonoidHom.id UnitAddCircle) q Q w c a +
            4 * (Q : ℝ) * s * 2 ^ a * a * δ := by
  let I : Fin a → CircleArc := fun _ => initialNoiseArc δ hδ.le hδone
  let E : ℝ := 4 * (Q : ℝ) * s * 2 ^ a * a * δ
  have hpoint (v : Fin a → ι) := circleCubeNorm_le_noised_average hQ q w c (fun j => u j (v j)) hδ hδone
  have hav := (FiniteLaw.independent p).real_mono hpoint
  rw [FiniteLaw.real_add, FiniteLaw.real_const] at hav
  have hhaar := Probability.joint_noised_average_le_haar p u I (fun _ => B)
    (fun j A hA => hbound j A hA) (circleCubeNorm (a := a) q Q w c)
    (measurable_circleCubeNorm q Q w c) (circleCubeNorm_nonneg q Q w c)
    (circleCubeNorm_le_one q Q w c)
  have heq : (∏ j : Fin a, B / (I j).length) = (B / δ) ^ a := by
    simp only [I, initialNoiseArc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [heq, integral_circleCubeNorm] at hhaar
  apply hav.trans
  dsimp only [I] at hhaar
  linarith

/-- Paper: lower elimination in b:local-window.
At the paper's noise scale σ/Q and original bound 24/Q, the exact loss is
(24/σ)^a and the boundary term is O(σ), uniformly in all retained offsets. -/
theorem lower_draw_cube_haar_comparison {ι : Type*} [Fintype ι] {a s : ℕ} {Q : ℕ}
    (hQ : 0 < Q) (q : ℕ) (w : Fin s → ℕ → ℝ) (c : Fin s → ℝ)
    (p : Fin a → FiniteLaw ι) (u : Fin a → ι → ℝ)
    {σ : ℝ} (hσ : 0 < σ) (hσone : σ ≤ 1)
    (hbound : ∀ j, ∀ A : ArcSet, A.length = σ / (Q : ℝ) →
      (p j).real (fun i => if (u j i : UnitAddCircle) ∈ A.carrier then 1 else 0) ≤ 24 / (Q : ℝ)) :
    (FiniteLaw.independent p).real (fun v => circleCubeNorm q Q w c
      (fun j => (u j (v j) : UnitAddCircle))) ≤
        (24 / σ) ^ a * haarWindowCorrelation (volume : Measure UnitAddCircle)
          (AddMonoidHom.id UnitAddCircle) q Q w c a +
            4 * s * 2 ^ a * a * σ := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hQone : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hδone : σ / (Q : ℝ) ≤ 1 := (div_le_iff₀ hQr).mpr (by nlinarith)
  have h := independent_cubeNorm_le_haar hQ q w c p u (div_pos hσ hQr) hδone hbound
  have hquot : ((24 : ℝ) / Q) / (σ / Q) = 24 / σ := by field_simp
  rw [hquot] at h
  convert h using 1 <;> field_simp <;> ring

end GelfondSarnak.Local
