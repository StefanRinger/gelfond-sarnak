import GelfondSarnak.Foundation.CircleMeasure
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Pi

/-! # Simultaneous actual slope choice for integer torus tests

A nonzero integer coefficient vector defines a surjective continuous
homomorphism from the original slope torus to the circle. Haar measure
therefore gives its exact small-ball bound. A finite union leaves one
actual common slope vector whenever its displayed radius budget is less
than one. Representatives give real slopes in the original modulus box.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators ENNReal

namespace GelfondSarnak.PowerTransfer

/-- The genuine integer linear combination of the original group slopes. -/
def integerSlopeTorusForm {Group : Type*} [Fintype Group] (coefficient : Group → ℤ) :
    (Group → UnitAddCircle) →+ UnitAddCircle where
  toFun := fun slope => ∑ group, coefficient group • slope group
  map_zero' := by simp
  map_add' := by
    intro first second
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- Paper: b:sp-marg, b:sp-mix. An actual nonzero integer
slope vector has a genuinely onto circle map. A single nonzero original
coordinate supplies an explicit preimage; no independence assumption is
introduced for slopes in the same group. -/
theorem integerSlopeTorusForm_surjective {Group : Type*} [Fintype Group]
    (coefficient : Group → ℤ) (hcoefficient : coefficient ≠ 0) :
    Function.Surjective (integerSlopeTorusForm coefficient) := by
  have hex : ∃ group, coefficient group ≠ 0 := by
    by_contra h
    push_neg at h
    exact hcoefficient (funext h)
  obtain ⟨pivot, hpivot⟩ := hex
  intro target
  let representative : ℝ := (AddCircle.equivIco (1 : ℝ) 0 target).val
  let slope : Group → UnitAddCircle := fun group =>
    if group = pivot then ((representative / (coefficient pivot : ℝ) : ℝ) : UnitAddCircle) else 0
  refine ⟨slope, ?_⟩
  have hvalue : integerSlopeTorusForm coefficient slope =
      coefficient pivot • ((representative / (coefficient pivot : ℝ) : ℝ) : UnitAddCircle) := by
    simp [integerSlopeTorusForm, slope]
  rw [hvalue, ← AddCircle.coe_zsmul]
  have hpivotReal : (coefficient pivot : ℝ) ≠ 0 := by exact_mod_cast hpivot
  have hreal : coefficient pivot • (representative / (coefficient pivot : ℝ)) = representative := by
    rw [zsmul_eq_mul]
    field_simp [hpivotReal]
  rw [hreal]
  exact AddCircle.coe_equivIco

/-- Paper: b:sp-marg, b:sp-mix. The actual nonzero integer
slope test sends the unchanged full product Haar law to circle Haar law. -/
theorem integerSlopeTorusForm_measurePreserving {Group : Type*} [Fintype Group]
    (coefficient : Group → ℤ) (hcoefficient : coefficient ≠ 0) :
    MeasurePreserving (integerSlopeTorusForm coefficient) volume volume := by
  letI : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  apply (integerSlopeTorusForm coefficient).measurePreserving
  · change Continuous (fun slope : Group → UnitAddCircle =>
      ∑ group, coefficient group • slope group)
    fun_prop
  · exact integerSlopeTorusForm_surjective coefficient hcoefficient
  · simp

/-- Paper: b:sp-marg, b:sp-mix. Every literal nonzero integer
slope test has small-ball mass at most twice its actual radius, with
closed endpoints allowed. -/
theorem integerSlopeTorusForm_small_ball_measure {Group : Type*} [Fintype Group]
    (coefficient : Group → ℤ) (hcoefficient : coefficient ≠ 0) (radius : ℝ) :
    volume ((integerSlopeTorusForm coefficient) ⁻¹'
      Metric.closedBall (0 : UnitAddCircle) radius) ≤ ENNReal.ofReal (2 * radius) := by
  rw [(integerSlopeTorusForm_measurePreserving coefficient hcoefficient).measure_preimage
    measurableSet_closedBall.nullMeasurableSet, AddCircle.volume_closedBall]
  exact ENNReal.ofReal_le_ofReal (min_le_right _ _)

/-- Paper: b:sp-marg, b:sp-mix. The actual finite original
nonzero integer tests admit one simultaneous slope vector whenever their
explicit total small-ball budget is less than one. The union is formed
before a slope is selected; no good-event conditioning is used. -/
theorem exists_integerSlopeTorus_avoiding {Group Test : Type*}
    [Fintype Group] [Fintype Test] (coefficient : Test → Group → ℤ)
    (hcoefficient : ∀ test, coefficient test ≠ 0)
    (radius : Test → ℝ) (hradius : ∀ test, 0 ≤ radius test)
    (hbudget : (∑ test, 2 * radius test) < 1) :
    ∃ slope : Group → UnitAddCircle,
      ∀ test, radius test < ‖integerSlopeTorusForm (coefficient test) slope‖ := by
  letI : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  let bad : Test → Set (Group → UnitAddCircle) := fun test =>
    integerSlopeTorusForm (coefficient test) ⁻¹' Metric.closedBall (0 : UnitAddCircle) (radius test)
  by_contra hmissing
  push_neg at hmissing
  have hcover : (⋃ test, bad test) = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro slope
    obtain ⟨test, htest⟩ := hmissing slope
    apply Set.mem_iUnion.mpr
    refine ⟨test, ?_⟩
    simpa only [bad, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] using htest
  have hbound : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (∑ test, 2 * radius test) := by
    calc
      1 = volume (Set.univ : Set (Group → UnitAddCircle)) := by simp
      _ = volume (⋃ test, bad test) := congrArg volume hcover.symm
      _ ≤ ∑' test, volume (bad test) := measure_iUnion_le _
      _ = ∑ test, volume (bad test) := tsum_fintype _
      _ ≤ ∑ test, ENNReal.ofReal (2 * radius test) :=
        Finset.sum_le_sum (fun test _ =>
          integerSlopeTorusForm_small_ball_measure (coefficient test) (hcoefficient test) _)
      _ = ENNReal.ofReal (∑ test, 2 * radius test) :=
        (ENNReal.ofReal_sum_of_nonneg (fun test _ =>
          mul_nonneg (by norm_num) (hradius test))).symm
  have hstrict : ENNReal.ofReal (∑ test, 2 * radius test) < 1 :=
    (ENNReal.ofReal_lt_one).mpr hbudget
  exact not_le_of_gt hstrict hbound

/-- Paper: b:sp-marg, b:sp-mix. The real representatives in the
original positive modulus box have exactly the original integer torus
linear forms after division by that same modulus. -/
theorem integerSlopeTorusForm_real_representatives {Group : Type*} [Fintype Group]
    (coefficient : Group → ℤ) (slope : Group → UnitAddCircle) :
    (((∑ group, (coefficient group : ℝ) *
      (AddCircle.equivIco (1 : ℝ) 0 (slope group)).val) : ℝ) : UnitAddCircle) =
      integerSlopeTorusForm coefficient slope := by
  have hsum (indices : Finset Group) :
      (((∑ group ∈ indices, (coefficient group : ℝ) *
        (AddCircle.equivIco (1 : ℝ) 0 (slope group)).val) : ℝ) : UnitAddCircle) =
        ∑ group ∈ indices, coefficient group • slope group := by
    induction indices using Finset.induction_on with
    | empty => simp
    | @insert group indices hgroup ih =>
        rw [Finset.sum_insert hgroup, Finset.sum_insert hgroup, AddCircle.coe_add, ih]
        congr 1
        rw [← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_equivIco]
  exact hsum Finset.univ

/-- Paper: b:sp-marg, b:sp-mix. There are genuine simultaneous
real slopes in `[0,modulus)` satisfying every original nonzero integer
torus test, with the original modulus retained in each phase. -/
theorem exists_real_slopes_avoiding_integer_tests {Group Test : Type*}
    [Fintype Group] [Fintype Test] (modulus : ℝ) (hmodulus : 0 < modulus)
    (coefficient : Test → Group → ℤ) (hcoefficient : ∀ test, coefficient test ≠ 0)
    (radius : Test → ℝ) (hradius : ∀ test, 0 ≤ radius test)
    (hbudget : (∑ test, 2 * radius test) < 1) :
    ∃ slope : Group → ℝ,
      (∀ group, slope group ∈ Ico 0 modulus) ∧
      ∀ test, radius test < circleNorm
        (∑ group, (coefficient test group : ℝ) * (slope group / modulus)) := by
  obtain ⟨point, hpoint⟩ := exists_integerSlopeTorus_avoiding coefficient hcoefficient radius hradius hbudget
  let slope : Group → ℝ := fun group =>
    modulus * (AddCircle.equivIco (1 : ℝ) 0 (point group)).val
  have hquotient (group : Group) : slope group / modulus =
      (AddCircle.equivIco (1 : ℝ) 0 (point group)).val := by
    dsimp [slope]
    field_simp [hmodulus.ne']
  refine ⟨slope, ?_, ?_⟩
  · intro group
    have hrep := (AddCircle.equivIco (1 : ℝ) 0 (point group)).property
    constructor
    · exact mul_nonneg hmodulus.le hrep.1
    · dsimp [slope]
      have hupper : (AddCircle.equivIco (1 : ℝ) 0 (point group)).val < 1 := by
        simpa only [zero_add] using hrep.2
      simpa only [mul_one] using mul_lt_mul_of_pos_left hupper hmodulus
  · intro test
    simp_rw [hquotient]
    unfold circleNorm
    rw [integerSlopeTorusForm_real_representatives]
    exact hpoint test

end GelfondSarnak.PowerTransfer
