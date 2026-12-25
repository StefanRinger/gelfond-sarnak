import GelfondSarnak.Local.CubeCancellation
import GelfondSarnak.Carry.HaarTools

/-!
# Actual bounded-function cubes on the circle and the grid

The factors may be ordinary or centered automaton entries, including zeros and complex
conjugates.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical MeasureTheory MeasureTheory.Measure
open scoped BigOperators ComplexConjugate

/-- The actual multiplicative cube of an arbitrary complex-valued function. -/
def functionCube {G : Type*} [AddCommGroup G] {a : ℕ}
    (f : G → ℂ) (z : Fin a → G) (x : G) : ℂ :=
  ∏ ω : CubeVertex a, conjugatePow ω.card (f (x + ∑ i ∈ ω, z i))

/-- Paper: b:finite-window. The full actual cube splits into a
lower cube and its conjugate translate, also for nonunit entries. -/
theorem functionCube_cons {G : Type*} [AddCommGroup G] {a : ℕ}
    (f : G → ℂ) (t : G) (z : Fin a → G) (x : G) :
    functionCube f (Fin.cons t z) x =
      functionCube f z x * conj (functionCube f z (x + t)) := by
  unfold functionCube
  rw [prod_cube_succ, map_prod]
  congr 1
  · apply Finset.prod_congr rfl
    intro ω _
    rw [Finset.card_image_of_injective _ (Fin.succ_injective a), Finset.sum_image]
    · simp
    · exact (Fin.succ_injective a).injOn
  · apply Finset.prod_congr rfl
    intro ω _
    rw [Finset.card_insert_of_notMem (by simp), conjugatePow,
      Finset.card_image_of_injective _ (Fin.succ_injective a),
      Finset.sum_insert (by simp), Finset.sum_image]
    · simp [add_assoc]
    · exact (Fin.succ_injective a).injOn

/-- Paper: b:finite-window. Bounded actual entries give bounded
cube factors without normalizing any zero entries. -/
theorem norm_functionCube_le_one {G : Type*} [AddCommGroup G] {a : ℕ}
    (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (z : Fin a → G) (x : G) :
    ‖functionCube f z x‖ ≤ 1 := by
  unfold functionCube
  rw [norm_prod]
  simp_rw [Local.norm_conjugatePow]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hf _)

/-- Every finite iterate of complex conjugation is measurable. -/
theorem measurable_conjugatePow (n : ℕ) : Measurable (conjugatePow n) := by
  induction n with
  | zero => exact measurable_id
  | succ n ih => exact Complex.continuous_conj.measurable.comp ih

/-- Paper: b:finite-window. All actual cube coordinates are jointly
measurable whenever the original bounded entry function is measurable. -/
theorem measurable_functionCube {G : Type*} [AddCommGroup G]
    [MeasurableSpace G] [MeasurableAdd G] [MeasurableAdd₂ G] {a : ℕ}
    (f : G → ℂ) (hf : Measurable f) :
    Measurable (fun p : (Fin a → G) × G => functionCube f p.1 p.2) := by
  unfold functionCube
  apply Finset.measurable_prod
  intro ω _
  apply (measurable_conjugatePow ω.card).comp
  apply hf.comp
  exact measurable_snd.add (Finset.measurable_sum _ fun i _ =>
    (measurable_pi_apply i).comp measurable_fst)

/-- The original norm-averaged lower-cube correlation. -/
def functionWindowCorrelation {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    (μ : Measure G) (f : G → ℂ) (n : ℕ) : ℝ :=
  ∫ z : Fin n → G, ‖∫ x, functionCube f z x ∂μ‖
    ∂(Measure.pi fun _ : Fin n => μ)

/-- The full cube in the coordinate order of the Haar Cauchy--Schwarz step. -/
def doubledFunctionCube {G : Type*} [AddCommGroup G] {n : ℕ}
    (f : G → ℂ) (p : (Fin n → G) × (G × G)) : ℂ :=
  functionCube f (Fin.cons p.2.2 p.1 : Fin (n + 1) → G) p.2.1

/-- Paper: b:finite-window. The actual lower-cube correlation is nonnegative. -/
theorem functionWindowCorrelation_nonneg {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    (μ : Measure G) (f : G → ℂ) (n : ℕ) :
    0 ≤ functionWindowCorrelation μ f n := integral_nonneg fun _ => norm_nonneg _

/-- The doubled actual cube is jointly measurable. -/
theorem measurable_doubledFunctionCube {G : Type*} [AddCommGroup G]
    [MeasurableSpace G] [MeasurableAdd G] [MeasurableAdd₂ G] {n : ℕ}
    (f : G → ℂ) (hf : Measurable f) : Measurable (doubledFunctionCube (n := n) f) := by
  have hcoord : Measurable (fun p : (Fin n → G) × (G × G) =>
      ((Fin.cons p.2.2 p.1 : Fin (n + 1) → G), p.2.1)) := by
    apply Measurable.prodMk _ (measurable_fst.comp measurable_snd)
    apply measurable_pi_lambda
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact measurable_snd.comp measurable_snd
    · exact (measurable_pi_apply j).comp measurable_fst
  exact (measurable_functionCube f hf).comp hcoord

/-- Paper: b:finite-window. The actual Cauchy--Schwarz bound holds
for arbitrary bounded entry tables on either Haar input group. -/
theorem functionWindowCorrelation_sq_le {G : Type*} [AddCommGroup G]
    [MeasurableSpace G] [MeasurableAdd G] [MeasurableAdd₂ G] {n : ℕ}
    (μ : Measure G) [IsProbabilityMeasure μ] [IsAddLeftInvariant μ]
    (f : G → ℂ) (hf : Measurable f) (hbound : ∀ x, ‖f x‖ ≤ 1) :
    functionWindowCorrelation μ f n ^ 2 ≤
      (∫ p, doubledFunctionCube (n := n) f p
        ∂((Measure.pi fun _ : Fin n => μ).prod (μ.prod μ))).re := by
  let ν := Measure.pi fun _ : Fin n => μ
  have hF := measurable_doubledFunctionCube (n := n) f hf
  have hFi : Integrable (doubledFunctionCube (n := n) f) (ν.prod (μ.prod μ)) :=
    Integrable.of_bound hF.aestronglyMeasurable 1 (Filter.Eventually.of_forall
      fun p => norm_functionCube_le_one f hbound _ _)
  have hsection (z : Fin n → G) :
      Integrable (fun p : G × G => doubledFunctionCube f (z, p)) (μ.prod μ) :=
    Integrable.of_bound (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p => norm_functionCube_le_one f hbound _ _)
  have heq : (∫ p, doubledFunctionCube (n := n) f p ∂(ν.prod (μ.prod μ))) =
      ∫ z, ∫ x, ∫ t, functionCube f z x * conj (functionCube f z (x + t)) ∂μ ∂μ ∂ν := by
    rw [integral_prod _ hFi]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro z
    dsimp only
    rw [integral_prod _ (hsection z)]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun t => functionCube_cons f t z x
  rw [show ((Measure.pi fun _ : Fin n => μ).prod (μ.prod μ)) = ν.prod (μ.prod μ) from rfl, heq]
  exact sq_mean_norm_le_haar_correlation ν μ (fun z x => functionCube f z x)
    (measurable_functionCube f hf) (fun z x => norm_functionCube_le_one f hbound z x)

end
end GelfondSarnak.Automata
