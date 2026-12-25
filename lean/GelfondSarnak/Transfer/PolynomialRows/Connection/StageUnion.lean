module

public import GelfondSarnak.Transfer.PolynomialRows.Connection.Arithmetic
public import Mathlib.Data.Finset.Max

@[expose] public section

/-! # One original Type-II exceptional population for every possible stage

The finite stage family and its actual grids are fixed before inspecting
any original multiplier pair. Their union is counted under the unchanged
first-multiplier law and uniform second-multiplier law. The common scale
threshold precedes the leading coefficient, positions, multiplier length,
and first law. A later row selection may therefore choose its stage from
the original pair without changing the exceptional population.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer.PolynomialRows.Connection
open Filter Parameters TestGeometry Targets

/-- The original natural multiplier pair fails when it fails one of the
previously fixed actual stage grids. No polynomial family is united. -/
def typeIIStagePairBad {Stage : Type*} (data : GlobalData) (degree : ℕ)
    (hdegree : 1 ≤ degree) (positions : GlobalPosition data)
    {fixed : Stage → LocalFixed (globalLocalShape data degree 2 hdegree (Or.inr rfl))}
    {epsilon scale : Stage → ℝ}
    (grid : ∀ stage, LocalGrid (fixed stage) (epsilon stage) (scale stage))
    (prime : Stage → ℕ) (leading : ℝ) (first second : ℕ) : Prop :=
  ∃ stage, typeIIPairBad data degree hdegree positions (grid stage)
    (prime stage) leading first second

/-- The finite exceptional set uses the unchanged original dyadic pair
reader and exactly the union of the previously fixed stage events. -/
def originalTypeIIStageBadPairs {Stage : Type*} (data : GlobalData) (degree : ℕ)
    (hdegree : 1 ≤ degree) (positions : GlobalPosition data)
    {fixed : Stage → LocalFixed (globalLocalShape data degree 2 hdegree (Or.inr rfl))}
    {epsilon scale : Stage → ℝ}
    (grid : ∀ stage, LocalGrid (fixed stage) (epsilon stage) (scale stage))
    (prime : Stage → ℕ) (leading : ℝ) (M : ℕ) : Finset (ℕ × ℕ) :=
  originalTypeIIBadPairs M (fun pair =>
    typeIIStagePairBad data degree hdegree positions grid prime leading pair.1 pair.2)

/-- The exact sum of the original stagewise failure-density bounds. -/
def typeIIStageFailureSum {Stage : Type*} [Fintype Stage]
    (data : GlobalData) (degree : ℕ) (hdegree : 1 ≤ degree)
    (fixed : Stage → LocalFixed (globalLocalShape data degree 2 hdegree (Or.inr rfl)))
    (prime : Stage → ℕ) (epsilon zeta : Stage → ℝ) (Y : ℝ) : ℝ :=
  ∑ stage, typeIIPairBadConstant data degree hdegree
      (epsilon stage) (fixed stage).windowLength *
    (Y ^ zeta stage) ^ (-(30 * testOmega degree
      (primeProportion (data.bases.base (fixed stage).reference.2.1) (prime stage))
      (baseSeparation data.bases.base (fixed stage).reference.2.1)))

/-- Paper: b:sp-rows, b:sp-II, b:sp-scalar. Outside the original
stage union every actual stage is good, including a stage subsequently
selected from the original multiplier pair. -/
theorem typeIIStagePairBad_complement {Stage : Type*} (data : GlobalData)
    (degree : ℕ) (hdegree : 1 ≤ degree) (positions : GlobalPosition data)
    {fixed : Stage → LocalFixed (globalLocalShape data degree 2 hdegree (Or.inr rfl))}
    {epsilon scale : Stage → ℝ}
    (grid : ∀ stage, LocalGrid (fixed stage) (epsilon stage) (scale stage))
    (prime : Stage → ℕ) (leading : ℝ) (first second : ℕ) :
    ¬ typeIIStagePairBad data degree hdegree positions grid prime leading first second ↔
      ∀ stage, ¬ typeIIPairBad data degree hdegree positions (grid stage)
        (prime stage) leading first second := by
  simp only [typeIIStagePairBad, not_exists]

/-- Paper: b:sp-rows, b:sp-II, b:sp-scalar. The finite natural
exceptional set retains precisely the original dyadic rectangle and the
original stage union, without changing either multiplier reader. -/
theorem mem_originalTypeIIStageBadPairs {Stage : Type*} (data : GlobalData)
    (degree : ℕ) (hdegree : 1 ≤ degree) (positions : GlobalPosition data)
    {fixed : Stage → LocalFixed (globalLocalShape data degree 2 hdegree (Or.inr rfl))}
    {epsilon scale : Stage → ℝ}
    (grid : ∀ stage, LocalGrid (fixed stage) (epsilon stage) (scale stage))
    (prime : Stage → ℕ) (leading : ℝ) (M first second : ℕ) :
    (first, second) ∈ originalTypeIIStageBadPairs data degree hdegree positions
      grid prime leading M ↔
      first ∈ Finset.Ico M (2 * M) ∧ second ∈ Finset.Ico M (2 * M) ∧
        ∃ stage, typeIIPairBad data degree hdegree positions (grid stage)
          (prime stage) leading first second := by
  exact mem_originalTypeIIBadPairs M
    (fun pair => typeIIStagePairBad data degree hdegree positions grid prime leading pair.1 pair.2)
    first second

/-- Paper: b:sp-rows, b:sp-II, b:mb-upper, b:sp-scalar, b:glob-coefficient-uniformity. One scale threshold controls the finite union
of all actual stage events under the unchanged original pair law. The
bound is the exact sum of the proved stagewise density bounds. The same
theorem gives the literal natural-pair cardinality for the uniform first
law. -/
theorem eventually_uniform_typeII_stage_pair_bad_bound {Stage : Type*} [Fintype Stage]
    (data : GlobalData) (degree : ℕ) (hdegree : 1 ≤ degree) (hs : 2 ≤ degree)
    (fixed : Stage → LocalFixed (globalLocalShape data degree 2 hdegree (Or.inr rfl)))
    (prime : Stage → ℕ) (epsilon zeta : Stage → ℝ)
    (hindep : ∀ stage a, a ≠ (fixed stage).reference.2.1 →
      ¬ MultiplicativelyDependent (data.bases.base a)
        (data.bases.base (fixed stage).reference.2.1))
    (hprime : ∀ stage, (prime stage).Prime)
    (hprimeDiv : ∀ stage, prime stage ∣ data.bases.base (fixed stage).reference.2.1)
    (hepsilon : ∀ stage, 0 < epsilon stage)
    (hepsSmall : ∀ stage, epsilon stage ≤ 1 / 1000)
    (heps : ∀ stage, epsilon stage ≤ testOmega degree
      (primeProportion (data.bases.base (fixed stage).reference.2.1) (prime stage))
      (baseSeparation data.bases.base (fixed stage).reference.2.1) ^ 4)
    (hheight : ∀ stage, (fixed stage).heightScale (fixed stage).reference.2.1 =
      degreeConstant degree + testAlpha degree
        (primeProportion (data.bases.base (fixed stage).reference.2.1) (prime stage)))
    (hzeta : ∀ stage, 0 < zeta stage)
    {leadingLower : ℝ} (hleadingLower : 0 < leadingLower) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ grid : ∀ stage, LocalGrid (fixed stage) (epsilon stage) (Y ^ zeta stage),
      (∀ stage a, (grid stage).lowerHeight a =
        ceilingHeight (localBaseRadix (fixed stage) (epsilon stage) (Y ^ zeta stage) a)
          (Y ^ zeta stage) ((fixed stage).heightScale a)) →
      (∀ stage, (grid stage).retainedHeight =
        selectedHeight (localRadix (fixed stage) (epsilon stage) (Y ^ zeta stage))
          (Y ^ zeta stage) (testAlpha degree
            (primeProportion (data.bases.base (fixed stage).reference.2.1) (prime stage)))
          (degreeConstant degree)) →
      ∀ leading : ℝ, leadingLower ≤ leading →
      (∀ stage, leading ≤ (Y ^ zeta stage) ^ (testOmega degree
        (primeProportion (data.bases.base (fixed stage).reference.2.1) (prime stage))
        (baseSeparation data.bases.base (fixed stage).reference.2.1) ^ 4 / 100)) →
      ∀ positions : GlobalPosition data,
      (∀ stage a j, (positions a j : ℝ) ≤ (Y ^ zeta stage) ^ (testOmega degree
        (primeProportion (data.bases.base (fixed stage).reference.2.1) (prime stage))
        (baseSeparation data.bases.base (fixed stage).reference.2.1) ^ 4)) →
      ∀ (M : ℕ) (hM : 0 < M),
      (∀ stage, (Y ^ zeta stage) ^ (5000 * modulusConstant data.bases.count degree) ≤ (M : ℝ)) →
      ∀ outer : FiniteLaw (Fin M),
        letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
        (outer.prod (FiniteLaw.uniform (Fin M))).real
          (fun pair => if typeIIStagePairBad data degree hdegree positions grid prime leading
            (M + pair.1.val) (M + pair.2.val) then 1 else 0) ≤
          typeIIStageFailureSum data degree hdegree fixed prime epsilon zeta Y ∧
        ((originalTypeIIStageBadPairs data degree hdegree positions grid prime leading M).card : ℝ) ≤
          (M : ℝ) ^ 2 * typeIIStageFailureSum data degree hdegree fixed prime epsilon zeta Y := by
  have hper (stage : Stage) :=
    (tendsto_rpow_atTop (hzeta stage)).eventually
      (eventually_uniform_typeII_pair_bad_bound data degree hdegree hs (fixed stage)
        (hindep stage) (hprime stage) (hprimeDiv stage) (hepsilon stage)
        (hepsSmall stage) (heps stage) (hheight stage) hleadingLower)
  filter_upwards [eventually_all.mpr hper] with Y hstage
  intro grid hlower htarget leading hleadingLow hleadingHigh positions hpositions M hM hlength outer
  letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hbound (firstLaw : FiniteLaw (Fin M)) :
      (firstLaw.prod (FiniteLaw.uniform (Fin M))).real
        (fun pair => if typeIIStagePairBad data degree hdegree positions grid prime leading
          (M + pair.1.val) (M + pair.2.val) then 1 else 0) ≤
        typeIIStageFailureSum data degree hdegree fixed prime epsilon zeta Y := by
    convert finite_event_union_bound (firstLaw.prod (FiniteLaw.uniform (Fin M)))
      (fun stage pair => typeIIPairBad data degree hdegree positions (grid stage)
        (prime stage) leading (M + pair.1.val) (M + pair.2.val))
      (fun stage => typeIIPairBadConstant data degree hdegree
        (epsilon stage) (fixed stage).windowLength *
        (Y ^ zeta stage) ^ (-(30 * testOmega degree
          (primeProportion (data.bases.base (fixed stage).reference.2.1) (prime stage))
          (baseSeparation data.bases.base (fixed stage).reference.2.1))))
      (fun stage => hstage stage leading hleadingLow (hleadingHigh stage) (grid stage)
        (hlower stage) (htarget stage) positions (hpositions stage) M hM (hlength stage) firstLaw)
      <;> first | rfl | exact Iff.rfl
  refine ⟨hbound outer, ?_⟩
  exact originalTypeIIBadPairs_card_le M hM
    (fun pair => typeIIStagePairBad data degree hdegree positions grid prime leading pair.1 pair.2)
    (typeIIStageFailureSum data degree hdegree fixed prime epsilon zeta Y)
    (hbound (FiniteLaw.uniform (Fin M)))

/-- Paper: b:sp-rows, b:sp-II, b:sp-scalar. The exact deterministic
stage-error sum has one positive power of the outer scale, chosen by a
finite minimum before any multiplier pair. Inserting the positive number
one also handles an empty stage type. -/
theorem typeIIStageFailureSum_has_power_bound {Stage : Type*} [Fintype Stage]
    (data : GlobalData) (degree : ℕ) (hdegree : 1 ≤ degree) (hs : 2 ≤ degree)
    (fixed : Stage → LocalFixed (globalLocalShape data degree 2 hdegree (Or.inr rfl)))
    (prime : Stage → ℕ) (epsilon zeta : Stage → ℝ)
    (hindep : ∀ stage a, a ≠ (fixed stage).reference.2.1 →
      ¬ MultiplicativelyDependent (data.bases.base a)
        (data.bases.base (fixed stage).reference.2.1))
    (hprime : ∀ stage, (prime stage).Prime)
    (hprimeDiv : ∀ stage, prime stage ∣ data.bases.base (fixed stage).reference.2.1)
    (hzeta : ∀ stage, 0 < zeta stage) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y →
      typeIIStageFailureSum data degree hdegree fixed prime epsilon zeta Y ≤ C * Y ^ (-c) := by
  let omega : Stage → ℝ := fun stage => testOmega degree
    (primeProportion (data.bases.base (fixed stage).reference.2.1) (prime stage))
    (baseSeparation data.bases.base (fixed stage).reference.2.1)
  let K : Stage → ℝ := fun stage => typeIIPairBadConstant data degree hdegree
    (epsilon stage) (fixed stage).windowLength
  have homega (stage : Stage) : 0 < omega stage := by
    exact (testOmega_bounds hs
      (primeProportion_pos (data.bases.base_ge_two _) (hprime stage) (hprimeDiv stage))
      (primeProportion_bounds (data.bases.base_ge_two _) (prime stage)).2
      (baseSeparation_pos data.bases.base data.bases.base_ge_two
        (fixed stage).reference.2.1 (hindep stage))).1
  have hK (stage : Stage) : 0 < K stage :=
    typeIIPairBadConstant_pos data degree hdegree (epsilon stage) (fixed stage).windowLength
  let exponents : Finset ℝ := insert 1
    ((Finset.univ : Finset Stage).image (fun stage => zeta stage * (30 * omega stage)))
  have hne : exponents.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let c := exponents.min' hne
  let C := 1 + ∑ stage, K stage
  have hc : 0 < c := by
    apply (Finset.lt_min'_iff exponents hne).mpr
    intro exponent hmem
    rcases Finset.mem_insert.mp hmem with heq | hmem
    · rw [heq]
      norm_num
    · obtain ⟨stage, _, rfl⟩ := Finset.mem_image.mp hmem
      exact mul_pos (hzeta stage) (mul_pos (by norm_num) (homega stage))
  have hC : 0 < C := by
    have hsum : 0 ≤ ∑ stage, K stage :=
      Finset.sum_nonneg (fun stage _ => (hK stage).le)
    dsimp only [C]
    linarith
  have hcStage (stage : Stage) : c ≤ zeta stage * (30 * omega stage) := by
    apply Finset.min'_le
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr
      ⟨stage, Finset.mem_univ _, rfl⟩))
  refine ⟨c, C, hc, hC, ?_⟩
  intro Y hY
  calc
    typeIIStageFailureSum data degree hdegree fixed prime epsilon zeta Y =
        ∑ stage, K stage * (Y ^ zeta stage) ^ (-(30 * omega stage)) := rfl
    _ ≤ ∑ stage, K stage * Y ^ (-c) := by
      apply Finset.sum_le_sum
      intro stage _
      apply mul_le_mul_of_nonneg_left ?_ (hK stage).le
      rw [← Real.rpow_mul (zero_le_one.trans hY)]
      apply Real.rpow_le_rpow_of_exponent_le hY
      have hh := hcStage stage
      nlinarith only [hh]
    _ = (∑ stage, K stage) * Y ^ (-c) := (Finset.sum_mul _ _ _).symm
    _ ≤ C * Y ^ (-c) :=
      mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith)
        (Real.rpow_nonneg (zero_le_one.trans hY) _)

end GelfondSarnak.Transfer.PolynomialRows.Connection
