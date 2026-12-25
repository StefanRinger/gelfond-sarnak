module

public import GelfondSarnak.Probability.Independent
public import GelfondSarnak.Probability.ArcNoise
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

/-! # Exact independent arc-noise coupling in finitely many coordinates -/

set_option autoImplicit false
noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators

namespace GelfondSarnak.Probability

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- The joint density of independent uniform noises in the specified arcs. -/
def jointNoiseKernel (I : κ → CircleArc) (x : κ → UnitAddCircle) : ℝ :=
  ∏ j, arcNoiseKernel (I j) (x j)

theorem jointNoiseKernel_nonneg (I : κ → CircleArc) (x : κ → UnitAddCircle) :
    0 ≤ jointNoiseKernel I x :=
  Finset.prod_nonneg (fun j _ => arcNoiseKernel_nonneg (I j) (x j))

theorem measurable_jointNoiseKernel (I : κ → CircleArc) : Measurable (jointNoiseKernel I) :=
  Finset.measurable_prod _ (fun j _ => (measurable_arcNoiseKernel (I j)).comp (measurable_pi_apply j))

theorem integrable_jointNoiseKernel (I : κ → CircleArc) : Integrable (jointNoiseKernel I) :=
  Integrable.fintype_prod (fun j => integrable_arcNoiseKernel (I j))

/-- Independent uniform arc noises have exactly total mass one. -/
theorem integral_jointNoiseKernel (I : κ → CircleArc) (hI : ∀ j, 0 < (I j).length) :
    (∫ x, jointNoiseKernel I x) = 1 := by
  simp only [jointNoiseKernel]
  rw [integral_fintype_prod_volume_eq_prod]
  simp only [integral_arcNoiseKernel _ (hI _), Finset.prod_const_one]

/-- The actual density of all independent finite draws after independent arc noise. -/
def jointSmoothedDensity (p : κ → FiniteLaw ι) (u : κ → ι → ℝ)
    (I : κ → CircleArc) (x : κ → UnitAddCircle) : ℝ :=
  ∏ j, smoothedDensity (p j) (u j) (I j) (x j)

theorem jointSmoothedDensity_nonneg (p : κ → FiniteLaw ι) (u : κ → ι → ℝ)
    (I : κ → CircleArc) (x : κ → UnitAddCircle) : 0 ≤ jointSmoothedDensity p u I x :=
  Finset.prod_nonneg (fun j _ => smoothedDensity_nonneg (p j) (u j) (I j) (x j))

theorem measurable_jointSmoothedDensity (p : κ → FiniteLaw ι) (u : κ → ι → ℝ)
    (I : κ → CircleArc) : Measurable (jointSmoothedDensity p u I) :=
  Finset.measurable_prod _ (fun j _ =>
    (measurable_smoothedDensity (p j) (u j) (I j)).comp (measurable_pi_apply j))

theorem integrable_jointSmoothedDensity (p : κ → FiniteLaw ι) (u : κ → ι → ℝ)
    (I : κ → CircleArc) : Integrable (jointSmoothedDensity p u I) :=
  Integrable.fintype_prod (fun j => integrable_smoothedDensity (p j) (u j) (I j))

/-- The product density is exactly the original independent draw average. -/
theorem jointSmoothedDensity_eq_average (p : κ → FiniteLaw ι) (u : κ → ι → ℝ)
    (I : κ → CircleArc) (x : κ → UnitAddCircle) :
    jointSmoothedDensity p u I x = (FiniteLaw.independent p).real
      (fun v => jointNoiseKernel I (fun j => x j - (u j (v j) : UnitAddCircle))) := by
  exact (FiniteLaw.independent_real_product p
    (fun j i => arcNoiseKernel (I j) (x j - (u j i : UnitAddCircle)))).symm

theorem integral_jointSmoothedDensity (p : κ → FiniteLaw ι) (u : κ → ι → ℝ)
    (I : κ → CircleArc) (hI : ∀ j, 0 < (I j).length) :
    (∫ x, jointSmoothedDensity p u I x) = 1 := by
  simp only [jointSmoothedDensity]
  rw [integral_fintype_prod_volume_eq_prod]
  simp only [integral_smoothedDensity _ _ _ (hI _), Finset.prod_const_one]

/-- Paper: lower elimination in b:local-window.
Each original one-dimensional arc bound multiplies once in the actual joint density. -/
theorem jointSmoothedDensity_le (p : κ → FiniteLaw ι) (u : κ → ι → ℝ)
    (I : κ → CircleArc) (B : κ → ℝ)
    (hbound : ∀ j, ∀ A : ArcSet, A.length = (I j).length →
      (p j).real (fun i => if (u j i : UnitAddCircle) ∈ A.carrier then 1 else 0) ≤ B j)
    (x : κ → UnitAddCircle) :
    jointSmoothedDensity p u I x ≤ ∏ j, B j / (I j).length := by
  apply Finset.prod_le_prod₀
  · intro j _
    exact smoothedDensity_nonneg (p j) (u j) (I j) (x j)
  · intro j _
    exact smoothedDensity_le (p j) (u j) (I j) (B j) (hbound j) (x j)

/-- Multiplication by a measurable [0,1]-valued test preserves integrability. -/
theorem integrable_density_mul_test {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (d f : Ω → ℝ) (hd : Integrable d μ) (hdnonneg : ∀ x, 0 ≤ d x)
    (hf : Measurable f) (hfnonneg : ∀ x, 0 ≤ f x) (hfone : ∀ x, f x ≤ 1) :
    Integrable (fun x => d x * f x) μ := by
  apply Integrable.mono' hd (hd.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro x
  change ‖d x * f x‖ ≤ d x
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hdnonneg x) (hfnonneg x))]
  exact (mul_le_mul_of_nonneg_left (hfone x) (hdnonneg x)).trans_eq (mul_one _)

/-- Paper: lower elimination in b:local-window.
The exact joint finite-draw/noise average equals integration against the constructed density. -/
theorem joint_noised_average_eq_density (p : κ → FiniteLaw ι) (u : κ → ι → ℝ)
    (I : κ → CircleArc) (f : (κ → UnitAddCircle) → ℝ)
    (hf : Measurable f) (hfnonneg : ∀ x, 0 ≤ f x) (hfone : ∀ x, f x ≤ 1) :
    (FiniteLaw.independent p).real (fun v =>
      ∫ y, jointNoiseKernel I y * f (fun j => y j + (u j (v j) : UnitAddCircle))) =
      ∫ x, jointSmoothedDensity p u I x * f x := by
  have hi (v : κ → ι) : Integrable (fun x : κ → UnitAddCircle =>
      jointNoiseKernel I (fun j => x j - (u j (v j) : UnitAddCircle)) * f x) :=
    integrable_density_mul_test _ _
      ((integrable_jointNoiseKernel I).comp_sub_right (fun j => (u j (v j) : UnitAddCircle)))
      (fun x => jointNoiseKernel_nonneg _ _) hf hfnonneg hfone
  have htrans (v : κ → ι) :
      (∫ x : κ → UnitAddCircle, jointNoiseKernel I (fun j => x j - (u j (v j) : UnitAddCircle)) * f x) =
      ∫ y, jointNoiseKernel I y * f (fun j => y j + (u j (v j) : UnitAddCircle)) := by
    let b : κ → UnitAddCircle := fun j => (u j (v j) : UnitAddCircle)
    have heq : (fun x : κ → UnitAddCircle => jointNoiseKernel I (x - b) * f x) =
        (fun x => (fun y => jointNoiseKernel I y * f (y + b)) (x - b)) := by
      funext x
      simp only [sub_add_cancel]
    change (∫ x : κ → UnitAddCircle, jointNoiseKernel I (x - b) * f x) = _
    rw [heq]
    exact integral_sub_right_eq_self (fun y => jointNoiseKernel I y * f (y + b)) b
  symm
  simp_rw [jointSmoothedDensity_eq_average]
  unfold FiniteLaw.real
  simp only [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · simp only [integral_const_mul, htrans]
  · intro v _
    exact (hi v).const_mul _

/-- Paper: lower elimination in b:local-window.
Independent arc noise permits Haar domination with the product of the original marginal losses. -/
theorem joint_noised_average_le_haar (p : κ → FiniteLaw ι) (u : κ → ι → ℝ)
    (I : κ → CircleArc) (B : κ → ℝ)
    (hbound : ∀ j, ∀ A : ArcSet, A.length = (I j).length →
      (p j).real (fun i => if (u j i : UnitAddCircle) ∈ A.carrier then 1 else 0) ≤ B j)
    (f : (κ → UnitAddCircle) → ℝ)
    (hf : Measurable f) (hfnonneg : ∀ x, 0 ≤ f x) (hfone : ∀ x, f x ≤ 1) :
    (FiniteLaw.independent p).real (fun v =>
      ∫ y, jointNoiseKernel I y * f (fun j => y j + (u j (v j) : UnitAddCircle))) ≤
        (∏ j, B j / (I j).length) * ∫ x, f x := by
  rw [joint_noised_average_eq_density p u I f hf hfnonneg hfone, ← integral_const_mul]
  have hfi : Integrable f := by
    apply Integrable.of_bound hf.aestronglyMeasurable 1
    exact Filter.Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hfnonneg x)] using hfone x)
  apply integral_mono
    (integrable_density_mul_test _ _ (integrable_jointSmoothedDensity p u I)
      (jointSmoothedDensity_nonneg p u I) hf hfnonneg hfone) (hfi.const_mul _)
  intro x
  exact mul_le_mul_of_nonneg_right (jointSmoothedDensity_le p u I B hbound x) (hfnonneg x)

end GelfondSarnak.Probability
