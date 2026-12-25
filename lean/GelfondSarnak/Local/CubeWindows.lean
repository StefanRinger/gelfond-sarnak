module

public import GelfondSarnak.Local.HaarReplacement
public import GelfondSarnak.Local.WindowProduct
public import GelfondSarnak.Carry.CubeProduct

@[expose] public section

/-! # Exact signed-window representations of carry cubes -/

set_option autoImplicit false
noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators

namespace GelfondSarnak.Local

theorem circleWindow_add_real (q Q : ℕ) (w : ℕ → ℝ) (x : UnitAddCircle) (c : ℝ) :
    circleWindow q Q w (x + (c : UnitAddCircle)) = digitWindow q Q w (circleRepresentative x + c) := by
  conv_lhs => rw [← coe_circleRepresentative x, ← AddCircle.coe_add, circleWindow_coe]

/-- The signed weight of an actual cube factor. -/
def cubeFactorWeight {a s : ℕ} (w : Fin s → ℕ → ℝ) (j : Fin s × CubeVertex a) : ℕ → ℝ :=
  fun d => (-1 : ℝ) ^ j.2.card * w j.1 d

/-- The translated position of an actual cube factor. -/
def cubeFactorOffset {a s : ℕ} (c : Fin s → ℝ) (z : Fin a → ℝ) (j : Fin s × CubeVertex a) : ℝ :=
  (∑ i ∈ j.2, z i) + c j.1

/-- Paper: lower elimination in b:local-window.
The original cube phase is exactly a product of windows with signed weights. -/
theorem realCubePhase_eq_signed_windows {a s : ℕ} (q Q : ℕ)
    (w : Fin s → ℕ → ℝ) (c : Fin s → ℝ) (z : Fin a → ℝ) (x : UnitAddCircle) :
    e (realCubePhase q Q w c (circleRepresentative x) z) =
      shiftedWindowProduct Finset.univ (fun _ : Fin s × CubeVertex a => q) (fun _ => Q)
        (cubeFactorWeight w) (cubeFactorOffset c z) x := by
  unfold realCubePhase cubeSignedSum shiftedWindowProduct
  rw [e_sum, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro j _
  rw [e_sum]
  apply Finset.prod_congr rfl
  intro ω _
  rw [circleWindow_add_real]
  simp only [digitWindow, digitCharacter]
  dsimp only [cubeFactorWeight, cubeFactorOffset]
  change e ((-1 : ℝ) ^ ω.card * weightedDigitSum q (w j)
    (windowReadout Q (circleRepresentative x + (∑ i ∈ ω, z i) + c j))) =
      e (weightedDigitSum q (fun d => (-1 : ℝ) ^ ω.card * w j d)
        (windowReadout Q (circleRepresentative x + ((∑ i ∈ ω, z i) + c j))))
  rw [weightedDigitSum_mul]
  congr 3
  ring

/-- Actual carry cubes accept any real lifts of their circle increments. -/
theorem haarCubePhase_eq_real_lifts {a s : ℕ} (q Q : ℕ)
    (w : Fin s → ℕ → ℝ) (c : Fin s → ℝ) (z : Fin a → ℝ) (x : UnitAddCircle) :
    haarCubePhase (AddMonoidHom.id UnitAddCircle) q Q w c x
      (fun i => (z i : UnitAddCircle)) =
        realCubePhase q Q w c (circleRepresentative x) z := by
  apply haarCubePhase_eq_real
  · exact (coe_circleRepresentative x).symm
  · intro i; rfl

theorem integrable_realCubeCharacter {a s : ℕ} (q Q : ℕ)
    (w : Fin s → ℕ → ℝ) (c : Fin s → ℝ) (z : Fin a → ℝ) :
    Integrable (fun x : UnitAddCircle => e (realCubePhase q Q w c (circleRepresentative x) z)) := by
  have hm : Measurable (fun x : UnitAddCircle =>
      e (haarCubePhase (AddMonoidHom.id UnitAddCircle) q Q w c x (fun i => (z i : UnitAddCircle)))) :=
    measurable_e_haarCubePhase_of_coords (AddMonoidHom.id UnitAddCircle) measurable_id q Q w c
      (fun x : UnitAddCircle => x) (fun _ i => (z i : UnitAddCircle)) measurable_id (fun _ => measurable_const)
  simp_rw [haarCubePhase_eq_real_lifts] at hm
  exact Integrable.of_bound hm.aestronglyMeasurable 1
    (Filter.Eventually.of_forall (fun _ => (norm_e _).le))

/-- Perturbing cube increments shifts each factor by the corresponding subset sum. -/
theorem cubeFactorOffset_add {a s : ℕ} (c : Fin s → ℝ) (z η : Fin a → ℝ)
    (j : Fin s × CubeVertex a) :
    cubeFactorOffset c (fun i => z i + η i) j =
      cubeFactorOffset c z j + ∑ i ∈ j.2, η i := by
  simp only [cubeFactorOffset, Finset.sum_add_distrib]
  ring

/-- The real sum of at most a small perturbations has magnitude at most aδ. -/
theorem cube_subset_shift_le {a : ℕ} (η : Fin a → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hη : ∀ i, |η i| ≤ δ) (ω : CubeVertex a) : |∑ i ∈ ω, η i| ≤ (a : ℝ) * δ := by
  calc
    _ ≤ ∑ i ∈ ω, |η i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ ω, δ := Finset.sum_le_sum (fun i _ => hη i)
    _ = (ω.card : ℝ) * δ := by simp
    _ ≤ (a : ℝ) * δ := mul_le_mul_of_nonneg_right
      (by
        have hc : ω.card ≤ a := by simpa using Finset.card_le_card (Finset.subset_univ ω)
        exact_mod_cast hc) hδ

/-- Paper: lower elimination in b:local-window.
Independent noise in cube increments has only the original linear boundary cost. -/
theorem integral_norm_cube_noise_error {a s : ℕ} {Q : ℕ} (hQ : 0 < Q) (q : ℕ)
    (w : Fin s → ℕ → ℝ) (c : Fin s → ℝ) (z η : Fin a → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hη : ∀ i, |η i| ≤ δ) :
    (∫ x : UnitAddCircle,
      ‖e (realCubePhase q Q w c (circleRepresentative x) z) -
        e (realCubePhase q Q w c (circleRepresentative x) (fun i => z i + η i))‖) ≤
          4 * (Q : ℝ) * s * 2 ^ a * a * δ := by
  have h := integral_norm_windowProduct_sub_translate_le
    (Finset.univ : Finset (Fin s × CubeVertex a)) (fun _ => q) (fun _ => Q)
    (fun _ _ => hQ) (cubeFactorWeight w) (cubeFactorOffset c z)
    (fun j => ∑ i ∈ j.2, η i)
  simp_rw [realCubePhase_eq_signed_windows]
  have heq : cubeFactorOffset c (fun i => z i + η i) =
      fun j => cubeFactorOffset c z j + ∑ i ∈ j.2, η i := funext (cubeFactorOffset_add c z η)
  rw [heq]
  apply h.trans
  calc
    (∑ j : Fin s × CubeVertex a, 4 * (Q : ℝ) * |∑ i ∈ j.2, η i|) ≤
        ∑ _j : Fin s × CubeVertex a, 4 * (Q : ℝ) * ((a : ℝ) * δ) :=
      Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
        (cube_subset_shift_le η hδ hη j.2) (by positivity))
    _ = _ := by simp [CubeVertex, Fintype.card_finset]; ring

/-- Paper: lower elimination in b:local-window.
The norm of the Haar cube integral changes by the same uniform noise budget. -/
theorem cube_norm_noise_error {a s : ℕ} {Q : ℕ} (hQ : 0 < Q) (q : ℕ)
    (w : Fin s → ℕ → ℝ) (c : Fin s → ℝ) (z η : Fin a → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hη : ∀ i, |η i| ≤ δ) :
    |‖∫ x : UnitAddCircle, e (realCubePhase q Q w c (circleRepresentative x) z)‖ -
      ‖∫ x : UnitAddCircle, e (realCubePhase q Q w c (circleRepresentative x) (fun i => z i + η i))‖| ≤
        4 * (Q : ℝ) * s * 2 ^ a * a * δ := by
  apply (abs_norm_sub_norm_le _ _).trans
  rw [← integral_sub (integrable_realCubeCharacter q Q w c z)
    (integrable_realCubeCharacter q Q w c (fun i => z i + η i))]
  exact (norm_integral_le_integral_norm _).trans (integral_norm_cube_noise_error hQ q w c z η hδ hη)

end GelfondSarnak.Local
