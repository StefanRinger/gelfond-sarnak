module

public import GelfondSarnak.Drawing.ArcTranslation
public import GelfondSarnak.Selection.ClosedMultiplicationGeometry
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section

/-! # Adding actual uniform arc noise to an arbitrary finite law -/

set_option autoImplicit false
noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators ENNReal

namespace GelfondSarnak.Probability

/-- The probability density of uniform noise on the specified half-open arc. -/
def arcNoiseKernel (I : CircleArc) (x : UnitAddCircle) : ℝ :=
  I.length⁻¹ * if x ∈ I.toSet then 1 else 0

/-- Paper: lower elimination in b:local-window. -/
@[fun_prop] theorem measurable_arcNoiseKernel (I : CircleArc) : Measurable (arcNoiseKernel I) :=
  measurable_const.mul (measurable_const.ite I.measurableSet_toSet measurable_const)

/-- Paper: lower elimination in b:local-window. -/
theorem arcNoiseKernel_nonneg (I : CircleArc) (x : UnitAddCircle) : 0 ≤ arcNoiseKernel I x := by
  have hlen := I.length_nonneg
  unfold arcNoiseKernel
  split_ifs <;> positivity

/-- Paper: lower elimination in b:local-window. -/
theorem integrable_arcNoiseKernel (I : CircleArc) : Integrable (arcNoiseKernel I) := by
  change Integrable (fun x => I.length⁻¹ * I.toSet.indicator (fun _ => (1 : ℝ)) x)
  exact (integrable_const (1 : ℝ)).indicator I.measurableSet_toSet |>.const_mul _

/-- Paper: lower elimination in b:local-window.
The added arc noise has total mass exactly one. -/
theorem integral_arcNoiseKernel (I : CircleArc) (hI : 0 < I.length) :
    (∫ x : UnitAddCircle, arcNoiseKernel I x) = 1 := by
  change (∫ x : UnitAddCircle, I.length⁻¹ * I.toSet.indicator (fun _ => (1 : ℝ)) x) = 1
  rw [integral_const_mul, integral_indicator I.measurableSet_toSet, setIntegral_const]
  simp only [smul_eq_mul, mul_one, measureReal_def, I.volume_toSet,
    ENNReal.toReal_ofReal I.length_nonneg]
  exact inv_mul_cancel₀ hI.ne'

/-- The density of the finite sample plus independent uniform arc noise. -/
def smoothedDensity {ι : Type*} [Fintype ι] (p : FiniteLaw ι)
    (u : ι → ℝ) (I : CircleArc) (x : UnitAddCircle) : ℝ :=
  p.real (fun i => arcNoiseKernel I (x - (u i : UnitAddCircle)))

/-- Paper: lower elimination in b:local-window. -/
theorem smoothedDensity_nonneg {ι : Type*} [Fintype ι] (p : FiniteLaw ι)
    (u : ι → ℝ) (I : CircleArc) (x : UnitAddCircle) : 0 ≤ smoothedDensity p u I x :=
  p.real_nonneg (fun _ => arcNoiseKernel_nonneg I _)

/-- Paper: lower elimination in b:local-window. -/
theorem measurable_smoothedDensity {ι : Type*} [Fintype ι] (p : FiniteLaw ι)
    (u : ι → ℝ) (I : CircleArc) : Measurable (smoothedDensity p u I) := by
  unfold smoothedDensity FiniteLaw.real
  fun_prop

/-- Paper: lower elimination in b:local-window. -/
theorem integrable_smoothedDensity {ι : Type*} [Fintype ι] (p : FiniteLaw ι)
    (u : ι → ℝ) (I : CircleArc) : Integrable (smoothedDensity p u I) := by
  unfold smoothedDensity FiniteLaw.real
  apply integrable_finset_sum
  intro i _
  exact ((integrable_arcNoiseKernel I).comp_sub_right (u i : UnitAddCircle)).const_mul _

/-- Paper: lower elimination in b:local-window.
No independence among the original sample coordinates is needed for normalization. -/
theorem integral_smoothedDensity {ι : Type*} [Fintype ι] (p : FiniteLaw ι)
    (u : ι → ℝ) (I : CircleArc) (hI : 0 < I.length) :
    (∫ x : UnitAddCircle, smoothedDensity p u I x) = 1 := by
  unfold smoothedDensity FiniteLaw.real
  rw [integral_finsetSum]
  · simp only [integral_const_mul, integral_sub_right_eq_self,
      integral_arcNoiseKernel I hI, mul_one, p.total]
  · intro i _
    exact ((integrable_arcNoiseKernel I).comp_sub_right (u i : UnitAddCircle)).const_mul _

/-- Paper: lower elimination in b:local-window.
The original arc marginal bounds the actual smoothed density pointwise. -/
theorem smoothedDensity_le {ι : Type*} [Fintype ι] (p : FiniteLaw ι)
    (u : ι → ℝ) (I : CircleArc) (B : ℝ)
    (hbound : ∀ A : ArcSet, A.length = I.length →
      p.real (fun i => if (u i : UnitAddCircle) ∈ A.carrier then 1 else 0) ≤ B)
    (x : UnitAddCircle) : smoothedDensity p u I x ≤ B / I.length := by
  let xr : ℝ := (AddCircle.equivIco (1 : ℝ) 0 x).val
  have hxr : (xr : UnitAddCircle) = x := AddCircle.coe_equivIco
  let A : CircleArc := ⟨xr - I.start - I.length, I.length, I.length_nonneg, I.length_le_one⟩
  have hevent (i : ι) (hi : x - (u i : UnitAddCircle) ∈ I.toSet) :
      (u i : UnitAddCircle) ∈ A.closedHull.carrier := by
    obtain ⟨y, hy, hyeq⟩ := I.asArcSet.subset_hull hi
    change y ∈ Icc I.start (I.start + I.length) at hy
    refine ⟨xr - y, ⟨?_, ?_⟩, ?_⟩
    · dsimp [A]
      linarith [hy.2]
    · dsimp [A]
      linarith [hy.1]
    · rw [AddCircle.coe_sub, hxr, hyeq]
      abel
  unfold smoothedDensity arcNoiseKernel
  rw [p.real_const_mul]
  calc
    I.length⁻¹ * p.real (fun i => if x - (u i : UnitAddCircle) ∈ I.toSet then 1 else 0) ≤
        I.length⁻¹ * p.real (fun i => if (u i : UnitAddCircle) ∈ A.closedHull.carrier then 1 else 0) := by
      apply mul_le_mul_of_nonneg_left (p.real_mono ?_) (inv_nonneg.mpr I.length_nonneg)
      intro i
      by_cases hi : x - (u i : UnitAddCircle) ∈ I.toSet
      · simp [hi, hevent i hi]
      · simp only [hi, ite_false]
        split_ifs <;> norm_num
    _ ≤ I.length⁻¹ * B := mul_le_mul_of_nonneg_left (hbound A.closedHull rfl) (inv_nonneg.mpr I.length_nonneg)
    _ = _ := by ring

end GelfondSarnak.Probability
