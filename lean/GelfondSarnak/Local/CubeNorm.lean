module

public import GelfondSarnak.Local.CubeWindows
public import GelfondSarnak.Probability.JointNoise

@[expose] public section

/-! # The measurable cube norm used in the lower elimination -/

set_option autoImplicit false
noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators

namespace GelfondSarnak.Local

/-- The norm of the actual base-point Haar integral for fixed cube increments. -/
def circleCubeNorm {a s : ℕ} (q Q : ℕ) (w : Fin s → ℕ → ℝ)
    (c : Fin s → ℝ) (z : Fin a → UnitAddCircle) : ℝ :=
  ‖∫ x : UnitAddCircle, e (haarCubePhase (AddMonoidHom.id UnitAddCircle) q Q w c x z)‖

theorem circleCubeNorm_nonneg {a s : ℕ} (q Q : ℕ) (w : Fin s → ℕ → ℝ)
    (c : Fin s → ℝ) (z : Fin a → UnitAddCircle) : 0 ≤ circleCubeNorm q Q w c z := norm_nonneg _

theorem circleCubeNorm_le_one {a s : ℕ} (q Q : ℕ) (w : Fin s → ℕ → ℝ)
    (c : Fin s → ℝ) (z : Fin a → UnitAddCircle) : circleCubeNorm q Q w c z ≤ 1 := by
  letI : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  apply (norm_integral_le_of_norm_le_const (μ := (volume : Measure UnitAddCircle)) (C := (1 : ℝ))
    (Filter.Eventually.of_forall (fun _ => (norm_e _).le))).trans_eq
  simp

theorem measurable_circleCubeNorm {a s : ℕ} (q Q : ℕ) (w : Fin s → ℕ → ℝ)
    (c : Fin s → ℝ) : Measurable (circleCubeNorm (a := a) q Q w c) := by
  have hm := measurable_e_haarCubePhase_of_coords (a := a) (AddMonoidHom.id UnitAddCircle)
    measurable_id q Q w c (fun p : (Fin a → UnitAddCircle) × UnitAddCircle => p.2)
    (fun p => p.1) measurable_snd (fun i => (measurable_pi_apply i).comp measurable_fst)
  exact hm.stronglyMeasurable.integral_prod_right'.norm.measurable

/-- Integrating the concrete cube norm is exactly the carry correlation. -/
theorem integral_circleCubeNorm {a s : ℕ} (q Q : ℕ) (w : Fin s → ℕ → ℝ)
    (c : Fin s → ℝ) :
    (∫ z, circleCubeNorm (a := a) q Q w c z) =
      haarWindowCorrelation (volume : Measure UnitAddCircle) (AddMonoidHom.id UnitAddCircle) q Q w c a := rfl

theorem circleCubeNorm_real_lifts {a s : ℕ} (q Q : ℕ) (w : Fin s → ℕ → ℝ)
    (c : Fin s → ℝ) (z : Fin a → ℝ) :
    circleCubeNorm q Q w c (fun i => (z i : UnitAddCircle)) =
      ‖∫ x : UnitAddCircle, e (realCubePhase q Q w c (circleRepresentative x) z)‖ := by
  simp only [circleCubeNorm, haarCubePhase_eq_real_lifts]

/-- Paper: lower elimination in b:local-window.
The actual norm-averaged cube is stable under uniformly small increment noise. -/
theorem circleCubeNorm_add_noise_le {a s : ℕ} {Q : ℕ} (hQ : 0 < Q) (q : ℕ)
    (w : Fin s → ℕ → ℝ) (c : Fin s → ℝ) (z : Fin a → ℝ)
    (y : Fin a → UnitAddCircle) {δ : ℝ} (hδ : 0 ≤ δ)
    (hy : ∀ i, |circleRepresentative (y i)| ≤ δ) :
    circleCubeNorm q Q w c (fun i => (z i : UnitAddCircle)) ≤
      circleCubeNorm q Q w c (fun i => y i + (z i : UnitAddCircle)) +
        4 * (Q : ℝ) * s * 2 ^ a * a * δ := by
  have h := cube_norm_noise_error hQ q w c z (fun i => circleRepresentative (y i)) hδ hy
  rw [← circleCubeNorm_real_lifts, ← circleCubeNorm_real_lifts] at h
  have heq : (fun i => ((z i + circleRepresentative (y i) : ℝ) : UnitAddCircle)) =
      fun i => y i + (z i : UnitAddCircle) := by
    funext i
    rw [AddCircle.coe_add, coe_circleRepresentative, add_comm]
  rw [heq] at h
  linarith [(le_abs_self _).trans h]

/-- The uniform noise arc beginning at zero. -/
def initialNoiseArc (δ : ℝ) (hδ : 0 ≤ δ) (hδone : δ ≤ 1) : CircleArc :=
  ⟨0, δ, hδ, hδone⟩

/-- Nonzero noise density places every real coordinate in the original [0,δ) arc. -/
theorem joint_initial_noise_support {a : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (hδone : δ ≤ 1)
    (y : Fin a → UnitAddCircle)
    (hy : Probability.jointNoiseKernel (fun _ : Fin a => initialNoiseArc δ hδ hδone) y ≠ 0) :
    ∀ i, |circleRepresentative (y i)| ≤ δ := by
  intro i
  have hi : Probability.arcNoiseKernel (initialNoiseArc δ hδ hδone) (y i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp hy i (Finset.mem_univ _)
  have hmem : y i ∈ (initialNoiseArc δ hδ hδone).toSet := by
    by_contra hn
    apply hi
    simp only [Probability.arcNoiseKernel, hn, ite_false, mul_zero]
  have hrep : circleRepresentative (y i) < δ := by
    change (↑(AddCircle.equivIco (1 : ℝ) (0 : ℝ) (y i)) : ℝ) < 0 + δ at hmem
    simpa only [circleRepresentative, zero_add] using hmem
  have hnonneg : 0 ≤ circleRepresentative (y i) := (AddCircle.equivIco 1 0 (y i)).property.1
  rw [abs_of_nonneg hnonneg]
  exact hrep.le

end GelfondSarnak.Local
