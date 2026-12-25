import GelfondSarnak.PisotNumeration.CCubeLJoint
import GelfondSarnak.PisotNumeration.CCubeReduce

/-!
# Integrating the fixed-offset bound (`c:cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:cube` (the final averaging over the data):
for good offsets the joint failure probability of the base point and the directions is small,
and bad offsets have small mass; everywhere the inner integral is at most `1`.

* `ccubeL_slice_integral`: `∫ vol(P_y) dπ(y) = (π ⊗ vol)(P)`.
* `ccubeL_integrate`: the abstract averaging lemma.
* `distZ` arithmetic: `ccubeL_distZ_add`, `ccubeL_distZ_zmul`, `ccubeL_distZ_nonneg`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory ProbabilityTheory

theorem ccubeL_distZ_nonneg (t : ℝ) : 0 ≤ distZ t := abs_nonneg _

theorem ccubeL_distZ_le_int (t : ℝ) (k : ℤ) : distZ t ≤ |t - k| := round_le t k

theorem ccubeL_distZ_add (s t : ℝ) : distZ (s + t) ≤ distZ s + distZ t := by
  refine (ccubeL_distZ_le_int (s + t) (round s + round t)).trans ?_
  push_cast
  rw [show s + t - ((round s : ℝ) + round t) = (s - round s) + (t - round t) by ring]
  exact abs_add_le _ _

theorem ccubeL_distZ_zmul (n : ℤ) (t : ℝ) : distZ (n * t) ≤ |(n : ℝ)| * distZ t := by
  refine (ccubeL_distZ_le_int (n * t) (n * round t)).trans ?_
  push_cast
  rw [show (n : ℝ) * t - n * round t = n * (t - round t) by ring, abs_mul]
  rfl

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem ccubeL_slice_integral {J : ℕ} (π : Measure (Fin J → CTorV β)) [IsProbabilityMeasure π]
    {P : Set ((Fin J → CTorV β) × CTorV β)} (hP : MeasurableSet P) :
    ∫ y, (volume (Prod.mk y ⁻¹' P)).toReal ∂π = ((π.prod volume) P).toReal := by
  rw [Measure.prod_apply hP, integral_toReal (measurable_measure_prodMk_left hP).aemeasurable
    (Filter.Eventually.of_forall fun y => measure_lt_top _ _)]

theorem ccubeL_slice_integrable {J : ℕ} (π : Measure (Fin J → CTorV β)) [IsProbabilityMeasure π]
    {P : Set ((Fin J → CTorV β) × CTorV β)} (hP : MeasurableSet P) (A : ℝ) :
    Integrable (fun y => A + (volume (Prod.mk y ⁻¹' P)).toReal) π := by
  refine (integrable_const A).add ?_
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (measurable_measure_prodMk_left hP).ennreal_toReal.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact (measureReal_le_one (μ := (volume : Measure (CTorV β))) (s := Prod.mk y ⁻¹' P))

/-- Paper: c:cube (averaging over the data). -/
theorem ccubeL_integrate {r J W : ℕ} (θ : Fin r → ℝ) (μ : Measure (Fin r → CTorV β))
    [IsFiniteMeasure μ] (ν : Fin J → Kernel (Fin r → CTorV β) (CTorV β))
    [∀ i, IsMarkovKernel (ν i)] {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (Bad : Set (Fin r → CTorV β)) (P : (Fin r → CTorV β) → Set ((Fin J → CTorV β) × CTorV β))
    (hPm : ∀ c, MeasurableSet (P c))
    (hinner : ∀ᵐ c ∂μ, c ∉ Bad → ∀ y,
      ‖∫ x, ccubeProd (ccubeZs W) θ c y x‖ ≤ A + (volume (Prod.mk y ⁻¹' P c)).toReal)
    (hgood : ∀ c ∉ Bad, (((Measure.pi fun i => ν i c).prod volume) (P c)).toReal ≤ B) :
    ∫ c, ∫ y, ‖∫ x, ccubeProd (ccubeZs W) θ c y x‖ ∂(Measure.pi fun i => ν i c) ∂μ ≤
      (A + B) * (μ Set.univ).toReal + (μ Bad).toReal := by
  classical
  set Bad' := toMeasurable μ Bad with hBad'
  have hBm : MeasurableSet Bad' := measurableSet_toMeasurable μ Bad
  set h : (Fin r → CTorV β) → ℝ :=
    fun c => ∫ y, ‖∫ x, ccubeProd (ccubeZs W) θ c y x‖ ∂(Measure.pi fun i => ν i c) with hh
  have hpt : ∀ᵐ c ∂μ, h c ≤ A + B + Bad'.indicator (fun _ => (1 : ℝ)) c := by
    filter_upwards [hinner] with c hc
    by_cases hcb : c ∈ Bad'
    · rw [Set.indicator_of_mem hcb]
      have := (ccube_outer_bounds (Z := ccubeZs W) θ ν c).2
      linarith
    · rw [Set.indicator_of_notMem hcb, add_zero]
      have hcb' : c ∉ Bad := fun h' => hcb (subset_toMeasurable μ Bad h')
      calc h c ≤ ∫ y, (A + (volume (Prod.mk y ⁻¹' P c)).toReal) ∂(Measure.pi fun i => ν i c) :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              (ccubeL_slice_integrable _ (hPm c) A)
              (Filter.Eventually.of_forall fun y => hc hcb' y)
        _ = A + (((Measure.pi fun i => ν i c).prod volume) (P c)).toReal := by
            rw [integral_add (integrable_const A)
              ((ccubeL_slice_integrable _ (hPm c) 0).congr
                (Filter.Eventually.of_forall fun y => by simp)), integral_const,
              ccubeL_slice_integral _ (hPm c)]
            simp
        _ ≤ A + B := by linarith [hgood c hcb']
  have hint : Integrable (fun c => A + B + Bad'.indicator (fun _ => (1 : ℝ)) c) μ :=
    (integrable_const _).add ((integrable_const (1 : ℝ)).indicator hBm)
  calc ∫ c, h c ∂μ ≤ ∫ c, (A + B + Bad'.indicator (fun _ => (1 : ℝ)) c) ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun c =>
          (ccube_outer_bounds (Z := ccubeZs W) θ ν c).1) hint hpt
    _ = (A + B) * (μ Set.univ).toReal + (μ Bad).toReal := by
        rw [integral_add (integrable_const _) ((integrable_const (1 : ℝ)).indicator hBm),
          integral_const, integral_indicator hBm, integral_const]
        simp only [smul_eq_mul, Measure.real, Measure.restrict_apply_univ, mul_one]
        rw [hBad', measure_toMeasurable]
        ring

end GelfondSarnak.PisotNumeration
