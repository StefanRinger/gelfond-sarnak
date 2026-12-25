import GelfondSarnak.Targets.Local
import GelfondSarnak.Local.ConclusionQuantifiers
import GelfondSarnak.Local.LocalEpsilonCap
import GelfondSarnak.Transfer.FloorWindowProduct
import GelfondSarnak.Transfer.PolynomialDigitWeightPhase
import GelfondSarnak.Transfer.CommonWeightTranslation
import GelfondSarnak.Transfer.OriginalIntervalContraction
import GelfondSarnak.Power.OriginalPowerGrid
import GelfondSarnak.Power.OriginalRowCoordinates
import GelfondSarnak.Power.OriginalRetainedPowerApproximation
import GelfondSarnak.Power.PowerAffineForm
import GelfondSarnak.Power.PowerCoordinateMovement
import GelfondSarnak.Power.PowerRootTests
import GelfondSarnak.Power.RetainedArcCounting

/-! # Common local assembly bridge for nonintegral power inputs

This module collects the shared non-polynomial local-transfer components used
by both the Type-I and Type-II power arithmetic proofs:

1. Circle-arc enlargement under approximation error and Taylor floor-crossing stability.
2. Original signed power phase `originalPowerPhase`, shifted twist polynomial,
   local-root-test congruence, and agreement with `localWindowProduct` whenever
   no Taylor floor crossing occurs.
3. Unconditional three-tier interval contraction (`BadRow ∪ BadRoot` plus Taylor
   floor-crossing elimination via weighted translation of the indicator `floorBad`).
4. `Targets.LocalOffsetTests` from retained arc counting (`RetainedArcCounting`).
5. Non-circular `powerLocalFixed` record, eventual grid modulus/height bounds,
   weight-height radius comparisons, and `RowNonresonance` transport.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace GelfondSarnak.PowerTransfer

open Classical Polynomial Filter Set Targets Parameters Transfer TestGeometry
open scoped BigOperators ComplexConjugate

section CircleAndFloor

/-- Paper: `b:sp-base`. Enlarge a half-open circle arc symmetrically by `err`,
capping its length at `1` if `arc.length + 2 * err` exceeds `1`. -/
def circleArcEnlarge (arc : CircleArc) {err : ℝ} (herr : 0 ≤ err) : CircleArc where
  start := arc.start - err
  length := min 1 (arc.length + 2 * err)
  length_nonneg := le_min zero_le_one (by linarith [arc.length_nonneg])
  length_le_one := min_le_left _ _

/-- The enlarged arc has length at most `arc.length + 2 * err`. -/
theorem circleArcEnlarge_length_le (arc : CircleArc) {err : ℝ} (herr : 0 ≤ err) :
    (circleArcEnlarge arc herr).length ≤ arc.length + 2 * err :=
  min_le_right _ _

/-- Paper: `b:sp-base`. Approximating an element of `arc` within `err`
lands inside `circleArcEnlarge arc herr`. -/
theorem circleArcEnlarge_contains {arc : CircleArc} {err α β : ℝ}
    (herr : 0 ≤ err) (hα : arc.contains α) (hdiff : |α - β| ≤ err) :
    (circleArcEnlarge arc herr).contains β := by
  by_cases hfull : 1 ≤ arc.length + 2 * err
  · change Int.fract (β - (arc.start - err)) < min 1 (arc.length + 2 * err)
    rw [min_eq_left hfull]
    exact Int.fract_lt_one _
  · have hsumLt : arc.length + 2 * err < 1 := lt_of_not_ge hfull
    change Int.fract (α - arc.start) < arc.length at hα
    change Int.fract (β - (arc.start - err)) < min 1 (arc.length + 2 * err)
    rw [min_eq_right hsumLt.le]
    let k : ℤ := Int.floor (α - arc.start)
    have hfl : (k : ℝ) ≤ α - arc.start := Int.floor_le _
    have hfr : Int.fract (α - arc.start) = (α - arc.start) - (k : ℝ) := by
      simp only [Int.fract, k]
    have hfr0 : 0 ≤ (α - arc.start) - (k : ℝ) := by
      rw [← hfr]
      exact Int.fract_nonneg _
    have hbd : -err ≤ β - α ∧ β - α ≤ err := by
      have h' := abs_le.mp hdiff
      constructor <;> linarith
    have hid : β - (arc.start - err) - (k : ℝ) =
        ((α - arc.start) - (k : ℝ)) + err + (β - α) := by ring
    have hlo : (k : ℝ) ≤ β - (arc.start - err) := by linarith
    have hhi : β - (arc.start - err) < (k : ℝ) + 1 := by linarith
    have hfloorβ : Int.floor (β - (arc.start - err)) = k :=
      Int.floor_eq_iff.mpr ⟨hlo, hhi⟩
    rw [Int.fract, hfloorβ, hid]
    linarith

/-- Paper: `b:sp-pbox`. If `a` stays farther than `δ` from every integer,
then any `b` within `δ` of `a` has the exact same integer floor. -/
theorem int_floor_eq_of_approx_of_circleNorm_gt {a b δ : ℝ}
    (hδ : 0 ≤ δ) (happrox : |a - b| ≤ δ) (hfar : δ < circleNorm a) :
    Int.floor a = Int.floor b := by
  let k : ℤ := Int.floor a
  have hkLo : (k : ℝ) ≤ a := Int.floor_le a
  have hkHi : a < (k : ℝ) + 1 := Int.lt_floor_add_one a
  have h1 : circleNorm a ≤ a - (k : ℝ) := by
    have heq : circleNorm a = circleNorm (a - (k : ℝ)) :=
      (circleNorm_sub_int a k).symm
    rw [heq]
    calc circleNorm (a - (k : ℝ)) ≤ |a - (k : ℝ)| := circleNorm_le_abs _
      _ = a - (k : ℝ) := abs_of_nonneg (sub_nonneg.mpr hkLo)
  have h2 : circleNorm a ≤ (k : ℝ) + 1 - a := by
    have heq : circleNorm a = circleNorm (a - ((k + 1 : ℤ) : ℝ)) :=
      (circleNorm_sub_int a (k + 1)).symm
    rw [heq]
    calc circleNorm (a - ((k + 1 : ℤ) : ℝ)) ≤ |a - ((k + 1 : ℤ) : ℝ)| := circleNorm_le_abs _
      _ = ((k + 1 : ℤ) : ℝ) - a := by
          rw [abs_sub_comm a ((k + 1 : ℤ) : ℝ), abs_of_nonneg (by push_cast; linarith)]
      _ = (k : ℝ) + 1 - a := by push_cast; ring
  have hdiff : -δ ≤ a - b ∧ a - b ≤ δ := abs_le.mp happrox
  have hblo : (k : ℝ) ≤ b := by linarith
  have hbhi : b < (k : ℝ) + 1 := by linarith
  exact (Int.floor_eq_iff.mpr ⟨hblo, hbhi⟩).symm

/-- Contrapositive of floor stability: differing floors within error `δ` force
`circleNorm a ≤ δ`. -/
theorem power_circleNorm_le_of_floor_ne {a b δ : ℝ}
    (hδ : 0 ≤ δ) (happrox : |a - b| ≤ δ) (hne : Int.floor a ≠ Int.floor b) :
    circleNorm a ≤ δ := by
  by_contra h
  push_neg at h
  exact hne (int_floor_eq_of_approx_of_circleNorm_gt hδ happrox h)

end CircleAndFloor

section PowerPhaseAndWindow

/-- The original signed power-input phase with the original common zero extension. -/
def originalPowerPhase (shape : LocalShape) (scale c : ℝ) (weights : LocalWeights shape)
    (multiplier : Fin shape.groups → ℝ) (position : LocalLabel shape → ℝ)
    (twist : ℝ[X]) (n : ℝ) : ℂ :=
  if ∀ label : LocalLabel shape,
      0 ≤ Int.floor (scale * Real.rpow (multiplier label.1 * n + position label) c) then
    e (∑ group, (-1 : ℝ) ^ group.val * twist.eval (multiplier group * n)) *
      ∏ label : LocalLabel shape, conjugatePow label.1.val
        (digitCharacter (shape.base label.2.1) (weights label.2.1 label.2.2)
          (Int.floor (scale * Real.rpow (multiplier label.1 * n + position label) c)).toNat)
  else 0

/-- Paper: `b:sp-inner`, `b:sp-trans`. The original signed power phase has norm at most one. -/
theorem norm_originalPowerPhase_le_one (shape : LocalShape) (scale c : ℝ)
    (weights : LocalWeights shape) (multiplier : Fin shape.groups → ℝ)
    (position : LocalLabel shape → ℝ) (twist : ℝ[X]) (n : ℝ) :
    ‖originalPowerPhase shape scale c weights multiplier position twist n‖ ≤ 1 := by
  unfold originalPowerPhase
  split_ifs
  · simp only [norm_mul, norm_e, norm_prod, Local.norm_conjugatePow, norm_digitCharacter,
      Finset.prod_const_one, mul_one, le_refl]
  · simp

private theorem conjugatePow_zero' (n : ℕ) : conjugatePow n 0 = 0 := by
  apply norm_eq_zero.mp
  rw [Local.norm_conjugatePow]
  simp

private theorem conjugatePow_e' (n : ℕ) (x : ℝ) :
    conjugatePow n (e x) = e ((-1 : ℝ) ^ n * x) := by
  induction n with
  | zero =>
      simp [conjugatePow]
  | succ n ih =>
      simp only [conjugatePow, ih, pow_succ]
      rw [← e_neg]
      congr 1
      ring

/-- Paper: `b:sp-pol`, `b:sp-I`, `b:sp-II`. For one or two groups, the signed power phase
is the product of the global digit-weight phases at the multiplicative arguments. -/
theorem originalPowerPhase_eq_digitWeightGlobalPhase_product (data : GlobalData)
    (degree groups : ℕ) (hdegree : 1 ≤ degree) (hgroups : groups = 1 ∨ groups = 2)
    (scale c : ℝ) (positions : GlobalPosition data) (weights : GlobalDigitWeight data)
    (twist : ℝ[X]) (multiplier : Fin groups → ℕ) (n : ℕ) :
    originalPowerPhase (globalLocalShape data degree groups hdegree hgroups) scale c weights
      (fun group => (multiplier group : ℝ))
      (fun label => (positions label.2.1 label.2.2 : ℝ)) twist (n : ℝ) =
      ∏ group : Fin groups,
        conjugatePow group.val
          (digitWeightGlobalPhase data (fun x => scale * Real.rpow x c)
            positions weights twist (multiplier group * n)) := by
  let shape := globalLocalShape data degree groups hdegree hgroups
  let good (group : Fin groups) : Prop :=
    ∀ (a : Fin data.bases.count) (j : Fin (data.positionCount a)),
      nonnegativeArgument (fun x => scale * Real.rpow x c) (multiplier group * n + positions a j)
  have hguard : (∀ label : LocalLabel shape,
      0 ≤ Int.floor (scale * Real.rpow ((multiplier label.1 : ℝ) * (n : ℝ) +
        (positions label.2.1 label.2.2 : ℝ)) c)) ↔ ∀ group, good group := by
    constructor
    · intro h group a j
      simpa only [nonnegativeArgument, Nat.cast_add, Nat.cast_mul] using h (group, ⟨a, j⟩)
    · intro h label
      simpa only [nonnegativeArgument, Nat.cast_add, Nat.cast_mul] using
        h label.1 label.2.1 label.2.2
  by_cases hall : ∀ group, good group
  · unfold originalPowerPhase
    split_ifs with hcond
    · rw [e_sum, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro group _
      unfold digitWeightGlobalPhase
      split_ifs with hgrp
      · simp only [Local.conjugatePow_mul, Local.conjugatePow_prod, conjugatePow_e',
          globalLocalShape, Nat.cast_mul, Nat.cast_add]
      · exfalso
        exact hgrp (hall group)
    · exfalso
      exact hcond (hguard.mpr hall)
  · unfold originalPowerPhase
    split_ifs with hcond
    · exfalso
      exact hall (hguard.mp hcond)
    · obtain ⟨group, hgroup⟩ := not_forall.mp hall
      symm
      apply Finset.prod_eq_zero_iff.mpr
      refine ⟨group, Finset.mem_univ _, ?_⟩
      unfold digitWeightGlobalPhase
      split_ifs with hgrp
      · exfalso
        exact hgroup hgrp
      · exact conjugatePow_zero' _

/-- Paper: `b:sp-I`. One-group specialization of
`originalPowerPhase_eq_digitWeightGlobalPhase_product`. -/
theorem originalPowerPhase_eq_digitWeightGlobalPhase_typeI (data : GlobalData)
    (degree : ℕ) (hdegree : 1 ≤ degree) (scale c : ℝ)
    (positions : GlobalPosition data) (weights : GlobalDigitWeight data)
    (twist : ℝ[X]) (multiplier n : ℕ) :
    originalPowerPhase (globalLocalShape data degree 1 hdegree (Or.inl rfl)) scale c weights
      (fun _ => (multiplier : ℝ))
      (fun label => (positions label.2.1 label.2.2 : ℝ)) twist (n : ℝ) =
      digitWeightGlobalPhase data (fun x => scale * Real.rpow x c)
        positions weights twist (multiplier * n) := by
  simpa only [Fin.prod_univ_one, Fin.val_zero, conjugatePow] using
    originalPowerPhase_eq_digitWeightGlobalPhase_product
      data degree 1 hdegree (Or.inl rfl) scale c positions weights twist (fun _ => multiplier) n

/-- Paper: `b:sp-II`. Two-group specialization of
`originalPowerPhase_eq_digitWeightGlobalPhase_product`. -/
theorem originalPowerPhase_eq_digitWeightGlobalPhase_typeII (data : GlobalData)
    (degree : ℕ) (hdegree : 1 ≤ degree) (scale c : ℝ)
    (positions : GlobalPosition data) (weights : GlobalDigitWeight data)
    (twist : ℝ[X]) (multiplier : Fin 2 → ℕ) (n : ℕ) :
    originalPowerPhase (globalLocalShape data degree 2 hdegree (Or.inr rfl)) scale c weights
      (fun group => (multiplier group : ℝ))
      (fun label => (positions label.2.1 label.2.2 : ℝ)) twist (n : ℝ) =
      digitWeightGlobalPhase data (fun x => scale * Real.rpow x c)
          positions weights twist (multiplier 0 * n) *
        conj (digitWeightGlobalPhase data (fun x => scale * Real.rpow x c)
          positions weights twist (multiplier 1 * n)) := by
  simpa only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, conjugatePow] using
    originalPowerPhase_eq_digitWeightGlobalPhase_product
      data degree 2 hdegree (Or.inr rfl) scale c positions weights twist multiplier n

/-- Shifted signed twist polynomial used by local power data. -/
def powerShiftedTwist (shape : LocalShape) (twist : ℝ[X])
    (multiplier : Fin shape.groups → ℝ) (center : ℝ) : ℝ[X] :=
  signedInputTwist shape twist multiplier center

/-- Evaluation identity for `powerShiftedTwist`. -/
theorem powerShiftedTwist_eval (shape : LocalShape) (twist : ℝ[X])
    (multiplier : Fin shape.groups → ℝ) (center z : ℝ) :
    (powerShiftedTwist shape twist multiplier center).eval z =
      ∑ group, (-1 : ℝ) ^ group.val * twist.eval (multiplier group * (center + z)) :=
  signedInputTwist_eval shape twist multiplier center z

/-- Degree bound for `powerShiftedTwist`. -/
theorem powerShiftedTwist_natDegree_le (shape : LocalShape) (twist : ℝ[X])
    (multiplier : Fin shape.groups → ℝ) (center : ℝ)
    (htwist : twist.natDegree ≤ shape.twistDegree) :
    (powerShiftedTwist shape twist multiplier center).natDegree ≤ shape.twistDegree := by
  unfold powerShiftedTwist signedInputTwist
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro group _
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  have hcomp : (PolynomialRows.scaledInputPolynomial twist (multiplier group)
      (multiplier group * center)).natDegree ≤ twist.natDegree := by
    unfold PolynomialRows.scaledInputPolynomial
    exact (Polynomial.natDegree_comp_le).trans (by
      have hX1 : (C (multiplier group) * X).natDegree ≤ 1 :=
        (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
      have hC0 : (C (multiplier group * center)).natDegree ≤ 1 := by
        rw [Polynomial.natDegree_C]
        omega
      have hdeg1 : (C (multiplier group) * X + C (multiplier group * center)).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans (max_le hX1 hC0)
      exact (Nat.mul_le_mul_left _ hdeg1).trans_eq (mul_one _))
  exact hcomp.trans htwist

/-- `LocalRootTests` depends only on `leading` and `returnModulus`. -/
theorem localRootTests_congr {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)
    {d₁ d₂ : LocalDatum shape}
    (hmod : d₁.returnModulus = d₂.returnModulus)
    (hlead : ∀ g, d₁.leading g = d₂.leading g)
    (h1 : LocalRootTests grid d₁) : LocalRootTests grid d₂ := by
  have hexpr (g a height k l) :
      localRootExpression grid d₂ g a height k l =
        localRootExpression grid d₁ g a height k l := by
    unfold localRootExpression
    rw [hmod, hlead g, hlead fixed.reference.1]
  by_cases hs : shape.degree = 1
  · simp only [LocalRootTests, hs, ite_true] at h1 ⊢
    refine ⟨hmod.symm.trans h1.1, ?_⟩
    intro g a height hlo hhi k l hk1 hl hkB
    rw [hexpr g a height k l]
    exact h1.2 g a height hlo hhi k l hk1 hl hkB
  · simp only [LocalRootTests, hs, ite_false] at h1 ⊢
    intro g a height hlo hhi k l hk1 hl hkB
    rw [hexpr g a height k l]
    exact h1 g a height hlo hhi k l hk1 hl hkB

/-- Paper: `b:sp-trans`, `b:sp-pbox`. If the Taylor polynomial datum approximates
the exact power `scale * (multiplier * (center + z) + position)^c` within `δ` at
a point where `circleNorm` of the exact power exceeds `δ` (so the floors match),
then the local window summand matches `originalPowerPhase`. -/
theorem originalPowerPhase_eq_localWindowProduct_of_approx {shape : LocalShape}
    (fixed : LocalFixed shape) (epsilon N scale c : ℝ) (weights : LocalWeights shape)
    (multiplier : Fin shape.groups → ℝ) (position : LocalLabel shape → ℝ)
    (twist : ℝ[X]) (center : ℝ) (datum : LocalDatum shape) (x t : ℕ) (δ : ℝ)
    (hQ : ∀ a, 2 ≤ localBaseRadix fixed epsilon N a)
    (hw : ∀ a j, weights a j 0 = 0)
    (htwist : datum.twist = powerShiftedTwist shape twist multiplier center)
    (hδ : 0 ≤ δ)
    (happrox : ∀ label : LocalLabel shape,
      |scale * Real.rpow (multiplier label.1 * (center + ((x : ℝ) + (datum.step : ℝ) * (t : ℝ))) +
          position label) c -
        (datum.polynomial label).eval ((x : ℝ) + (datum.step : ℝ) * (t : ℝ))| ≤ δ)
    (hfar : ∀ label : LocalLabel shape,
      δ < circleNorm (scale * Real.rpow (multiplier label.1 *
        (center + ((x : ℝ) + (datum.step : ℝ) * (t : ℝ))) + position label) c))
    (hnonneg : ∀ label : LocalLabel shape,
      0 ≤ Int.floor (scale * Real.rpow (multiplier label.1 *
        (center + ((x : ℝ) + (datum.step : ℝ) * (t : ℝ))) + position label) c))
    (hupper : ∀ label : LocalLabel shape,
      Int.floor (scale * Real.rpow (multiplier label.1 *
        (center + ((x : ℝ) + (datum.step : ℝ) * (t : ℝ))) + position label) c) <
        (localBaseRadix fixed epsilon N label.2.1 : ℤ) ^
          localUpperHeight fixed epsilon N label.2.1) :
    e (datum.twist.eval ((x : ℝ) + (datum.step : ℝ) * (t : ℝ))) *
      localWindowProduct fixed epsilon N weights datum x t =
        originalPowerPhase shape scale c weights multiplier position twist
          (center + ((x : ℝ) + (datum.step : ℝ) * (t : ℝ))) := by
  have hfl (label : LocalLabel shape) :
      Int.floor ((datum.polynomial label).eval ((x : ℝ) + (datum.step : ℝ) * (t : ℝ))) =
        Int.floor (scale * Real.rpow (multiplier label.1 *
          (center + ((x : ℝ) + (datum.step : ℝ) * (t : ℝ))) + position label) c) :=
    (int_floor_eq_of_approx_of_circleNorm_gt hδ (happrox label) (hfar label)).symm
  rw [localWindowProduct_eq_floorCharacters fixed epsilon N weights datum x t hQ hw
    (fun label => by rw [hfl label]; exact hnonneg label)
    (fun label => by rw [hfl label]; exact hupper label)]
  unfold originalPowerPhase
  split_ifs
  congr 1
  · rw [htwist, powerShiftedTwist_eval]
  · apply Finset.prod_congr rfl
    intro label _
    rw [hfl label]

/-- Uniform finite product law on `(x, t) ∈ Fin Z × Fin T`. -/
def innerUniformLaw (Z T : ℕ) [Nonempty (Fin Z)] [Nonempty (Fin T)] :
    FiniteLaw (Fin Z × Fin T) :=
  (FiniteLaw.uniform (Fin Z)).prod (FiniteLaw.uniform (Fin T))

/-- Averaging the shifted model over `innerUniformLaw` equals `localInnerMean`. -/
theorem innerUniformLaw_complex_eq_localInnerMean {shape : LocalShape}
    (fixed : LocalFixed shape) (epsilon N : ℝ) (weights : LocalWeights shape)
    (datum : LocalDatum shape) [Nonempty (Fin (localOuterLength N))]
    [Nonempty (Fin (localInnerLength fixed epsilon N))] :
    (innerUniformLaw (localOuterLength N) (localInnerLength fixed epsilon N)).complex
        (fun xt => e (datum.twist.eval ((xt.1.val : ℝ) + (datum.step : ℝ) * (xt.2.val : ℝ))) *
          localWindowProduct fixed epsilon N weights datum xt.1.val xt.2.val) =
      localInnerMean fixed epsilon N weights datum := by
  rw [innerUniformLaw, FiniteLaw.prod_complex, FiniteLaw.uniform_complex, Fintype.card_fin]
  simp only [FiniteLaw.uniform_complex, Fintype.card_fin, localInnerMean,
    div_eq_mul_inv, mul_inv, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro j _
  ring

end PowerPhaseAndWindow

section IntervalContraction

/-- Paper: `b:sp-trans`, `b:sp-inner`. Three-tier unconditional interval contraction
on an arbitrary local `epsilon`:
1. `badRow` is deleted via `weight ≤ N^height` (`Transfer.normalized_original_exception_deletion`);
2. `badRoot \ badRow` is deleted directly via `Drawing.weightMean ≤ 2`;
3. Outside `badRow ∪ badRoot`, Taylor floor-crossing mismatches between the actual
   shifted phase `G` and the model sum `value` are bounded by `2 * floorBad`,
   whose shifted weighted mean is absorbed using weighted translation `htransE`. -/
theorem original_interval_bound_from_power_translation {shape : LocalShape}
    (fixed : LocalFixed shape) (epsilon N : ℝ) (weights : LocalWeights shape)
    {L U : ℕ} [Nonempty (Fin U)] {ι : Type*} [Fintype ι] (inner : FiniteLaw ι)
    {Y : ℝ} (hY : 0 < Y) (hN : 1 ≤ N) (A : ℤ) (badRow badRoot : Finset ℕ)
    (weight : ℤ → Fin U → ℝ) (hweight : ∀ n u, 0 ≤ weight n u)
    (G : ℤ → ℂ) (hG : ∀ n, ‖G n‖ ≤ 1)
    (floorBad : ℤ → ℝ) (hfloorBad : ∀ n, 0 ≤ floorBad n ∧ floorBad n ≤ 1)
    (shift : Fin U → ι → ℤ)
    (datum : Fin L → Fin U → LocalDatum shape)
    (value : Fin L → Fin U → ι → ℂ)
    (hinner : ∀ n : Fin L, ∀ u,
      inner.complex (value n u) = localInnerMean fixed epsilon N weights (datum n u))
    (height : ℕ) {badRowConst mainBound : ℝ}
    (hheight : ∀ n u, weight n u ≤ N ^ (height : ℝ))
    (hbadRow : ((Finset.range L ∩ badRow).card : ℝ) ≤
      badRowConst * Y * N ^ (-(10 * (height : ℝ))))
    (hmeanGood : ∀ n ∈ Finset.range L, n ∉ badRow →
      Drawing.weightMean (fun u : Fin U => weight (A + n) u) ≤ 2)
    (htransG : ‖(Y : ℂ)⁻¹ * intervalSum A L G -
      (Y : ℂ)⁻¹ * intervalSum A L
        (fun n => ((FiniteLaw.uniform (Fin U)).prod inner).complex
          (fun p => (weight n p.1 : ℂ) * G (n + shift p.1 p.2)))‖ ≤ N ^ (-1 : ℝ))
    (htransE : ‖(Y : ℂ)⁻¹ * intervalSum A L (fun n => (floorBad n : ℂ)) -
      (Y : ℂ)⁻¹ * intervalSum A L
        (fun n => ((FiniteLaw.uniform (Fin U)).prod inner).complex
          (fun p => (weight n p.1 : ℂ) * (floorBad (n + shift p.1 p.2) : ℂ)))‖ ≤ N ^ (-1 : ℝ))
    (hmatch : ∀ n : Fin L, n.val ∉ badRow ∪ badRoot → ∀ u x,
      ‖G (A + (n.val : ℤ) + shift u x) - value n u x‖ ≤
        2 * floorBad (A + (n.val : ℤ) + shift u x))
    (hlocal : localContractionQuantity fixed epsilon N weights
      (originalPairData (originalIntervalMass Y (badRow ∪ badRoot))
        (originalIntervalMass_nonneg hY.le (badRow ∪ badRoot))
        (fun n : Fin L => weight (A + n.val)) (fun n => hweight (A + n.val)) datum)
      (fun _ => 1) ≤ mainBound) :
    ‖(Y : ℂ)⁻¹ * intervalSum A L G‖ ≤
      mainBound + 3 * N ^ (-1 : ℝ) + badRowConst * N ^ (-(9 * (height : ℝ))) +
        2 * ((Finset.range L ∩ badRoot).card : ℝ) / Y +
        2 * (Y⁻¹ * ∑ n ∈ Finset.range L, floorBad (A + n)) := by
  let bad := badRow ∪ badRoot
  let joint := (FiniteLaw.uniform (Fin U)).prod inner
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  let translatedG := (Y : ℂ)⁻¹ * intervalSum A L
    (fun n => joint.complex (fun p => (weight n p.1 : ℂ) * G (n + shift p.1 p.2)))
  let afterRowG := (Y : ℂ)⁻¹ * ∑ n ∈ Finset.range L, if n ∈ badRow then 0 else
    joint.complex (fun p => (weight (A + n) p.1 : ℂ) * G (A + n + shift p.1 p.2))
  let afterBadG := (Y : ℂ)⁻¹ * ∑ n ∈ Finset.range L, if n ∈ bad then 0 else
    joint.complex (fun p => (weight (A + n) p.1 : ℂ) * G (A + n + shift p.1 p.2))
  let modelSum : ℂ := ∑ n : Fin L,
    (originalIntervalMass Y bad n : ℂ) *
      joint.complex (fun p => (weight (A + n.val) p.1 : ℂ) * value n p.1 p.2)
  have hdeleteRow : ‖translatedG - afterRowG‖ ≤ badRowConst * N ^ (-(9 * (height : ℝ))) := by
    exact normalized_original_exception_deletion joint A L
      (fun n p => weight n p.1) (fun n p => G (n + shift p.1 p.2))
      badRow hY hNpos height (fun n p => hweight n p.1) (fun n p => hheight n p.1)
      (fun n p => hG _) hbadRow
  have hdeleteRoot : ‖afterRowG - afterBadG‖ ≤ 2 * ((Finset.range L ∩ badRoot).card : ℝ) / Y := by
    have hdiff : afterRowG - afterBadG =
        (Y : ℂ)⁻¹ * ∑ n ∈ Finset.range L,
          if n ∉ badRow ∧ n ∈ badRoot then
            joint.complex (fun p => (weight (A + n) p.1 : ℂ) * G (A + n + shift p.1 p.2))
          else 0 := by
      simp only [afterRowG, afterBadG, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro n _
      by_cases hrow : n ∈ badRow <;> by_cases hroot : n ∈ badRoot <;>
        simp [bad, hrow, hroot]
    rw [hdiff, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY]
    have hterm (n : ℕ) (hn : n ∈ Finset.range L) :
        ‖if n ∉ badRow ∧ n ∈ badRoot then
          joint.complex (fun p => (weight (A + n) p.1 : ℂ) * G (A + n + shift p.1 p.2))
          else 0‖ ≤ if n ∈ badRoot then (2 : ℝ) else 0 := by
      by_cases hcond : n ∉ badRow ∧ n ∈ badRoot
      · simp only [hcond, ite_true]
        have hmean : Drawing.weightMean (fun u : Fin U => weight (A + n) u) ≤ 2 :=
          hmeanGood n hn hcond.1
        calc ‖joint.complex (fun p => (weight (A + n) p.1 : ℂ) * G (A + n + shift p.1 p.2))‖
            ≤ joint.real (fun p => ‖(weight (A + n) p.1 : ℂ) * G (A + n + shift p.1 p.2)‖) :=
              joint.norm_complex_le _
          _ ≤ joint.real (fun p => weight (A + n) p.1) := by
              apply joint.real_mono
              intro p
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hweight _ _)]
              exact mul_le_of_le_one_right (hweight _ _) (hG _)
          _ = Drawing.weightMean (fun u : Fin U => weight (A + n) u) := by
              dsimp only [joint]
              rw [FiniteLaw.prod_real]
              simp only [FiniteLaw.real_const, FiniteLaw.uniform_real, Fintype.card_fin,
                Drawing.weightMean]
          _ ≤ 2 := hmean
      · simp only [hcond, ite_false, norm_zero]
        split_ifs <;> norm_num
    have hsum : ‖∑ n ∈ Finset.range L,
        if n ∉ badRow ∧ n ∈ badRoot then
          joint.complex (fun p => (weight (A + n) p.1 : ℂ) * G (A + n + shift p.1 p.2))
        else 0‖ ≤ 2 * ((Finset.range L ∩ badRoot).card : ℝ) := by
      calc _ ≤ ∑ n ∈ Finset.range L,
          ‖if n ∉ badRow ∧ n ∈ badRoot then
            joint.complex (fun p => (weight (A + n) p.1 : ℂ) * G (A + n + shift p.1 p.2))
          else 0‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.range L, (if n ∈ badRoot then (2 : ℝ) else 0) :=
            Finset.sum_le_sum hterm
        _ = 2 * ((Finset.range L ∩ badRoot).card : ℝ) := by
            rw [← Finset.sum_filter]
            simp only [Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter]
            ring
    calc Y⁻¹ * ‖∑ n ∈ Finset.range L, _‖
        ≤ Y⁻¹ * (2 * ((Finset.range L ∩ badRoot).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum (inv_pos.mpr hY).le
      _ = _ := by ring
  have hafterBadEq : afterBadG =
      ∑ n : Fin L, (originalIntervalMass Y bad n : ℂ) *
        joint.complex (fun p => (weight (A + n.val) p.1 : ℂ) *
          G (A + (n.val : ℤ) + shift p.1 p.2)) := by
    symm
    have h := originalIntervalMass_complex_sum (L := L) Y bad
      (fun n => joint.complex (fun p => (weight (A + n) p.1 : ℂ) * G (A + n + shift p.1 p.2)))
    simpa only [Fin.val_cast] using h
  have hdiffModel : ‖afterBadG - modelSum‖ ≤
      2 * (Y⁻¹ * ∑ n ∈ Finset.range L, floorBad (A + n)) + 2 * N ^ (-1 : ℝ) := by
    rw [hafterBadEq]
    have hsub :
        (∑ n : Fin L, (originalIntervalMass Y bad n : ℂ) *
            joint.complex (fun p => (weight (A + n.val) p.1 : ℂ) *
              G (A + (n.val : ℤ) + shift p.1 p.2)) -
          ∑ n : Fin L, (originalIntervalMass Y bad n : ℂ) *
            joint.complex (fun p => (weight (A + n.val) p.1 : ℂ) * value n p.1 p.2)) =
        ∑ n : Fin L, (originalIntervalMass Y bad n : ℂ) *
          joint.complex (fun p => (weight (A + n.val) p.1 : ℂ) *
            (G (A + (n.val : ℤ) + shift p.1 p.2) - value n p.1 p.2)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro n _
      rw [← mul_sub, ← FiniteLaw.complex_sub]
      congr 1
      apply congrArg joint.complex
      funext p
      ring
    rw [hsub]
    have hterm : ∀ n : Fin L,
        ‖(originalIntervalMass Y bad n : ℂ) *
          joint.complex (fun p => (weight (A + n.val) p.1 : ℂ) *
            (G (A + (n.val : ℤ) + shift p.1 p.2) - value n p.1 p.2))‖ ≤
        2 * (Y⁻¹ * (if n.val ∈ bad then 0 else
          joint.real (fun p => weight (A + n.val) p.1 *
            floorBad (A + (n.val : ℤ) + shift p.1 p.2)))) := by
      intro n
      by_cases hn : n.val ∈ bad
      · have hm0 : originalIntervalMass Y bad n = 0 := by
          simp [originalIntervalMass, hn]
        simp [hm0, hn]
      · have hm1 : originalIntervalMass Y bad n = Y⁻¹ := by
          simp [originalIntervalMass, hn]
        rw [hm1]
        simp only [hn, ite_false, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (inv_pos.mpr hY).le]
        have hjn : ‖joint.complex (fun p => (weight (A + n.val) p.1 : ℂ) *
            (G (A + (n.val : ℤ) + shift p.1 p.2) - value n p.1 p.2))‖ ≤
            2 * joint.real (fun p => weight (A + n.val) p.1 *
              floorBad (A + (n.val : ℤ) + shift p.1 p.2)) := by
          calc _ ≤ joint.real (fun p => ‖(weight (A + n.val) p.1 : ℂ) *
              (G (A + (n.val : ℤ) + shift p.1 p.2) - value n p.1 p.2)‖) :=
              joint.norm_complex_le _
            _ ≤ joint.real (fun p => 2 * (weight (A + n.val) p.1 *
                floorBad (A + (n.val : ℤ) + shift p.1 p.2))) := by
              apply joint.real_mono
              intro p
              have hw0 : 0 ≤ weight (A + (n.val : ℤ)) p.1 := hweight _ _
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw0]
              have hm := mul_le_mul_of_nonneg_left (hmatch n hn p.1 p.2) hw0
              linarith
            _ = 2 * joint.real (fun p => weight (A + n.val) p.1 *
                floorBad (A + (n.val : ℤ) + shift p.1 p.2)) := joint.real_const_mul _ _
        calc Y⁻¹ * ‖joint.complex _‖ ≤ Y⁻¹ * (2 * joint.real _) :=
              mul_le_mul_of_nonneg_left hjn (inv_pos.mpr hY).le
          _ = _ := by ring
    have hsum1 :
        ‖∑ n : Fin L, (originalIntervalMass Y bad n : ℂ) *
          joint.complex (fun p => (weight (A + n.val) p.1 : ℂ) *
            (G (A + (n.val : ℤ) + shift p.1 p.2) - value n p.1 p.2))‖ ≤
        2 * (Y⁻¹ * ∑ n : Fin L, joint.real (fun p => weight (A + n.val) p.1 *
          floorBad (A + (n.val : ℤ) + shift p.1 p.2))) := by
      calc ‖∑ n : Fin L, (originalIntervalMass Y bad n : ℂ) *
            joint.complex (fun p => (weight (A + n.val) p.1 : ℂ) *
              (G (A + (n.val : ℤ) + shift p.1 p.2) - value n p.1 p.2))‖
          ≤ ∑ n : Fin L, ‖(originalIntervalMass Y bad n : ℂ) *
              joint.complex (fun p => (weight (A + n.val) p.1 : ℂ) *
                (G (A + (n.val : ℤ) + shift p.1 p.2) - value n p.1 p.2))‖ := norm_sum_le _ _
        _ ≤ ∑ n : Fin L, 2 * (Y⁻¹ * (if n.val ∈ bad then 0 else
            joint.real (fun p => weight (A + n.val) p.1 *
              floorBad (A + (n.val : ℤ) + shift p.1 p.2)))) :=
            Finset.sum_le_sum (fun n _ => hterm n)
        _ ≤ ∑ n : Fin L, 2 * (Y⁻¹ *
            joint.real (fun p => weight (A + n.val) p.1 *
              floorBad (A + (n.val : ℤ) + shift p.1 p.2))) := by
            apply Finset.sum_le_sum
            intro n _
            by_cases hn : n.val ∈ bad
            · simp only [hn, ite_true, mul_zero]
              have hrnn : 0 ≤ joint.real (fun p => weight (A + n.val) p.1 *
                  floorBad (A + (n.val : ℤ) + shift p.1 p.2)) :=
                joint.real_nonneg (fun p => mul_nonneg (hweight _ _) (hfloorBad _).1)
              exact mul_nonneg (by norm_num) (mul_nonneg (inv_pos.mpr hY).le hrnn)
            · simp only [hn, ite_false, le_rfl]
        _ = _ := by simp only [← Finset.mul_sum]
    have hfin : ∑ n : Fin L, joint.real (fun p => weight (A + n.val) p.1 *
          floorBad (A + (n.val : ℤ) + shift p.1 p.2)) =
        ∑ n ∈ Finset.range L, joint.real (fun p => weight (A + (n : ℤ)) p.1 *
          floorBad (A + (n : ℤ) + shift p.1 p.2)) :=
      Fin.sum_univ_eq_sum_range (fun n : ℕ => joint.real (fun p => weight (A + (n : ℤ)) p.1 *
        floorBad (A + (n : ℤ) + shift p.1 p.2))) L
    have hfloorPos : 0 ≤ Y⁻¹ * ∑ n ∈ Finset.range L,
        joint.real (fun p => weight (A + n) p.1 * floorBad (A + n + shift p.1 p.2)) := by
      have hs : 0 ≤ ∑ n ∈ Finset.range L, joint.real (fun p => weight (A + n) p.1 *
          floorBad (A + n + shift p.1 p.2)) :=
        Finset.sum_nonneg (fun n _ =>
          joint.real_nonneg (fun p => mul_nonneg (hweight _ _) (hfloorBad _).1))
      exact mul_nonneg (inv_pos.mpr hY).le hs
    have hnormEq1 :
        Y⁻¹ * ∑ n ∈ Finset.range L, joint.real (fun p => weight (A + n) p.1 *
          floorBad (A + n + shift p.1 p.2)) =
        ‖(Y : ℂ)⁻¹ * intervalSum A L (fun n => joint.complex
          (fun p => (weight n p.1 : ℂ) * (floorBad (n + shift p.1 p.2) : ℂ)))‖ := by
      have hC : (Y : ℂ)⁻¹ * intervalSum A L (fun n => joint.complex
          (fun p => (weight n p.1 : ℂ) * (floorBad (n + shift p.1 p.2) : ℂ))) =
          ((Y⁻¹ * ∑ n ∈ Finset.range L, joint.real (fun p => weight (A + n) p.1 *
            floorBad (A + n + shift p.1 p.2)) : ℝ) : ℂ) := by
        simp only [intervalSum, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro n _
        rw [← complex_of_real]
        congr 1
        funext p
        simp [Complex.ofReal_mul]
      rw [hC, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hfloorPos]
    have hnormEq2 :
        ‖(Y : ℂ)⁻¹ * intervalSum A L (fun n => (floorBad n : ℂ))‖ =
          Y⁻¹ * ∑ n ∈ Finset.range L, floorBad (A + n) := by
      have hs0 : 0 ≤ Y⁻¹ * ∑ n ∈ Finset.range L, floorBad (A + n) :=
        mul_nonneg (inv_pos.mpr hY).le (Finset.sum_nonneg (fun n _ => (hfloorBad _).1))
      have hC : (Y : ℂ)⁻¹ * intervalSum A L (fun n => (floorBad n : ℂ)) =
          ((Y⁻¹ * ∑ n ∈ Finset.range L, floorBad (A + n) : ℝ) : ℂ) := by
        simp [intervalSum]
      rw [hC, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
    have htransBound :
        ‖(Y : ℂ)⁻¹ * intervalSum A L (fun n => joint.complex
            (fun p => (weight n p.1 : ℂ) * (floorBad (n + shift p.1 p.2) : ℂ)))‖ ≤
          Y⁻¹ * ∑ n ∈ Finset.range L, floorBad (A + n) + N ^ (-1 : ℝ) := by
      rw [← hnormEq2]
      calc ‖_‖ = ‖((Y : ℂ)⁻¹ * intervalSum A L (fun n => joint.complex _) -
            (Y : ℂ)⁻¹ * intervalSum A L (fun n => (floorBad n : ℂ))) +
            (Y : ℂ)⁻¹ * intervalSum A L (fun n => (floorBad n : ℂ))‖ := by
              congr 1; ring
        _ ≤ ‖(Y : ℂ)⁻¹ * intervalSum A L (fun n => (floorBad n : ℂ)) -
            (Y : ℂ)⁻¹ * intervalSum A L (fun n => joint.complex _)‖ +
            ‖(Y : ℂ)⁻¹ * intervalSum A L (fun n => (floorBad n : ℂ))‖ := by
              rw [norm_sub_rev]
              exact norm_add_le _ _
        _ ≤ N ^ (-1 : ℝ) + ‖(Y : ℂ)⁻¹ * intervalSum A L (fun n => (floorBad n : ℂ))‖ :=
            add_le_add htransE le_rfl
        _ = _ := by ring
    rw [hfin, hnormEq1] at hsum1
    calc _ ≤ 2 * ‖(Y : ℂ)⁻¹ * intervalSum A L (fun n => joint.complex
          (fun p => (weight n p.1 : ℂ) * (floorBad (n + shift p.1 p.2) : ℂ)))‖ := hsum1
      _ ≤ 2 * (Y⁻¹ * ∑ n ∈ Finset.range L, floorBad (A + n) + N ^ (-1 : ℝ)) :=
          mul_le_mul_of_nonneg_left htransBound (by norm_num)
      _ = _ := by ring
  have hmodelBound : ‖modelSum‖ ≤ mainBound := by
    have hmod := original_weighted_mean_le_local_contraction fixed epsilon N weights inner
      (originalIntervalMass Y bad) (originalIntervalMass_nonneg hY.le bad)
      (fun n : Fin L => weight (A + n.val)) (fun n => hweight (A + n.val))
      datum (fun _ _ => 1) value hinner
    simp only [one_mul] at hmod
    exact hmod.trans hlocal
  calc ‖(Y : ℂ)⁻¹ * intervalSum A L G‖
      = ‖((Y : ℂ)⁻¹ * intervalSum A L G - translatedG) +
          (translatedG - afterRowG) + (afterRowG - afterBadG) +
          (afterBadG - modelSum) + modelSum‖ := by
        congr 1; ring
    _ ≤ ‖(Y : ℂ)⁻¹ * intervalSum A L G - translatedG‖ +
        ‖translatedG - afterRowG‖ + ‖afterRowG - afterBadG‖ +
        ‖afterBadG - modelSum‖ + ‖modelSum‖ := by
        exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)
    _ ≤ N ^ (-1 : ℝ) + badRowConst * N ^ (-(9 * (height : ℝ))) +
        2 * ((Finset.range L ∩ badRoot).card : ℝ) / Y +
        (2 * (Y⁻¹ * ∑ n ∈ Finset.range L, floorBad (A + n)) + 2 * N ^ (-1 : ℝ)) + mainBound :=
        add_le_add (add_le_add (add_le_add (add_le_add htransG hdeleteRow) hdeleteRoot) hdiffModel)
          hmodelBound
    _ = _ := by ring

end IntervalContraction

section OffsetTests

/-- Paper: `b:sp-base`. Prove `Targets.LocalOffsetTests` for original pair data from
the retained arc count along `retainedPhase`, an upper Taylor approximation error `err`,
and bounded weight means outside `bad`. -/
theorem power_localOffsetTests_of_arc_count {shape : LocalShape}
    (fixed : LocalFixed shape) {epsilon N Y err arcErr : ℝ}
    (grid : LocalGrid fixed epsilon N)
    {L U : ℕ} (hY : 0 < Y) (hU : 0 < U) (herr : 0 ≤ err)
    (bad : Finset ℕ) (weight : ℤ → Fin U → ℝ) (hweight : ∀ n u, 0 ≤ weight n u) (A : ℤ)
    (hmean : ∀ n ∈ Finset.range L, n ∉ bad →
      Drawing.weightMean (fun u : Fin U => weight (A + n) u) ≤ 2)
    (datum : Fin L → Fin U → LocalDatum shape)
    (retainedPhase : LocalLabel shape → ℤ → ℝ)
    (htaylor : ∀ label ∈ fixed.retained, label ≠ fixed.reference →
      ∀ (n : Fin L) (_ : n.val ∉ bad) (u : Fin U) (x : Fin (localOuterLength N)),
      |(((datum n u).polynomial label).eval (x.val : ℝ) -
          ((datum n u).polynomial fixed.reference).eval (x.val : ℝ)) /
          (grid.targetModulus : ℝ) - retainedPhase label (A + (x.val : ℤ) + (n.val : ℤ))| ≤ err)
    (hZ : 0 < localOuterLength N)
    (harc : ∀ label ∈ fixed.retained, label ≠ fixed.reference →
      ∀ (x : Fin (localOuterLength N)) (I : CircleArc),
      ((Finset.univ.filter (fun n : Fin L =>
        I.contains (retainedPhase label (A + (x.val : ℤ) + (n.val : ℤ))))).card : ℝ) / Y ≤
        2 * I.length + arcErr)
    (hbudget : 8 * err + 2 * arcErr ≤ fixed.offsetBound * ((localRadix fixed epsilon N : ℝ) ^ 3)⁻¹)
    (hoffset4 : 4 ≤ fixed.offsetBound) :
    LocalOffsetTests grid
      (originalPairData (originalIntervalMass Y bad) (originalIntervalMass_nonneg hY.le bad)
        (fun n : Fin L => weight (A + n.val)) (fun n => hweight (A + n.val)) datum) := by
  intro label hlabel hne arc
  unfold localOffsetMass
  rw [Fintype.sum_equiv (originalPairEnumeration L U)
    (fun i => (originalPairData (originalIntervalMass Y bad)
      (originalIntervalMass_nonneg hY.le bad)
      (fun n : Fin L => weight (A + n.val)) (fun n => hweight (A + n.val)) datum).mass i * _)
    (fun nu => (originalIntervalMass Y bad nu.1 * weight (A + nu.1.val) nu.2 / U) *
      ((∑ x : Fin (localOuterLength N),
        if arc.contains ((((datum nu.1 nu.2).polynomial label).eval (x.val : ℝ) -
          ((datum nu.1 nu.2).polynomial fixed.reference).eval (x.val : ℝ)) /
          (grid.targetModulus : ℝ)) then (1 : ℝ) else 0) /
        (localOuterLength N : ℝ))) (by intro i; rfl)]
  rw [Fintype.sum_prod_type]
  let arc' := circleArcEnlarge arc herr
  have hpoint :
      ∑ n : Fin L, ∑ u : Fin U,
        (originalIntervalMass Y bad n * weight (A + n.val) u / U) *
          ((∑ x : Fin (localOuterLength N),
            if arc.contains ((((datum n u).polynomial label).eval (x.val : ℝ) -
              ((datum n u).polynomial fixed.reference).eval (x.val : ℝ)) /
              (grid.targetModulus : ℝ)) then (1 : ℝ) else 0) /
            (localOuterLength N : ℝ)) ≤
      ∑ n : Fin L, ∑ u : Fin U,
        (originalIntervalMass Y bad n * weight (A + n.val) u / U) *
          ((∑ x : Fin (localOuterLength N),
            if arc'.contains (retainedPhase label (A + (x.val : ℤ) + (n.val : ℤ)))
            then (1 : ℝ) else 0) / (localOuterLength N : ℝ)) := by
    apply Finset.sum_le_sum
    intro n _
    apply Finset.sum_le_sum
    intro u _
    have hcoeff : 0 ≤ originalIntervalMass Y bad n * weight (A + n.val) u / U :=
      div_nonneg (mul_nonneg (originalIntervalMass_nonneg hY.le bad n) (hweight _ _))
        (Nat.cast_nonneg _)
    by_cases hn : n.val ∈ bad
    · have hm0 : originalIntervalMass Y bad n = 0 := by simp [originalIntervalMass, hn]
      simp [hm0]
    · apply mul_le_mul_of_nonneg_left _ hcoeff
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply Finset.sum_le_sum
      intro x _
      by_cases hc : arc.contains ((((datum n u).polynomial label).eval (x.val : ℝ) -
          ((datum n u).polynomial fixed.reference).eval (x.val : ℝ)) /
          (grid.targetModulus : ℝ))
      · have htd := htaylor label hlabel hne n hn u x
        have hc' : arc'.contains (retainedPhase label (A + (x.val : ℤ) + (n.val : ℤ))) :=
          circleArcEnlarge_contains herr hc htd
        simp only [hc, hc', ite_true, le_refl]
      · simp only [hc, ite_false]
        split_ifs <;> norm_num
  have hcollapse :
      ∑ n : Fin L, ∑ u : Fin U,
        (originalIntervalMass Y bad n * weight (A + n.val) u / U) *
          ((∑ x : Fin (localOuterLength N),
            if arc'.contains (retainedPhase label (A + (x.val : ℤ) + (n.val : ℤ)))
            then (1 : ℝ) else 0) / (localOuterLength N : ℝ)) ≤
      (2 / (localOuterLength N : ℝ)) * ∑ x : Fin (localOuterLength N),
        ((Finset.univ.filter (fun n : Fin L =>
          arc'.contains (retainedPhase label (A + (x.val : ℤ) + (n.val : ℤ))))).card : ℝ) / Y := by
    have hswap :
        ∑ n : Fin L, ∑ u : Fin U,
          (originalIntervalMass Y bad n * weight (A + n.val) u / U) *
            ((∑ x : Fin (localOuterLength N),
              if arc'.contains (retainedPhase label (A + (x.val : ℤ) + (n.val : ℤ)))
              then (1 : ℝ) else 0) / (localOuterLength N : ℝ)) =
        ∑ n : Fin L, originalIntervalMass Y bad n *
          Drawing.weightMean (fun u : Fin U => weight (A + n.val) u) *
            ((∑ x : Fin (localOuterLength N),
              if arc'.contains (retainedPhase label (A + (x.val : ℤ) + (n.val : ℤ)))
              then (1 : ℝ) else 0) / (localOuterLength N : ℝ)) := by
      apply Finset.sum_congr rfl
      intro n _
      rw [← Finset.sum_mul]
      congr 1
      simp only [Drawing.weightMean, div_eq_mul_inv, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      ring
    rw [hswap]
    have hboundN :
        ∑ n : Fin L, originalIntervalMass Y bad n *
          Drawing.weightMean (fun u : Fin U => weight (A + n.val) u) *
            ((∑ x : Fin (localOuterLength N),
              if arc'.contains (retainedPhase label (A + (x.val : ℤ) + (n.val : ℤ)))
              then (1 : ℝ) else 0) / (localOuterLength N : ℝ)) ≤
        ∑ n : Fin L, (2 / Y) *
            ((∑ x : Fin (localOuterLength N),
              if arc'.contains (retainedPhase label (A + (x.val : ℤ) + (n.val : ℤ)))
              then (1 : ℝ) else 0) / (localOuterLength N : ℝ)) := by
      apply Finset.sum_le_sum
      intro n _
      have hsumNonneg : 0 ≤ (∑ x : Fin (localOuterLength N),
          if arc'.contains (retainedPhase label (A + (x.val : ℤ) + (n.val : ℤ)))
          then (1 : ℝ) else 0) / (localOuterLength N : ℝ) :=
        div_nonneg (Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
          (Nat.cast_nonneg _)
      by_cases hn : n.val ∈ bad
      · have hm0 : originalIntervalMass Y bad n = 0 := by simp [originalIntervalMass, hn]
        rw [hm0, zero_mul, zero_mul]
        exact mul_nonneg (div_nonneg (by norm_num) hY.le) hsumNonneg
      · have hm1 : originalIntervalMass Y bad n = Y⁻¹ := by simp [originalIntervalMass, hn]
        rw [hm1]
        have hmw := hmean n.val (Finset.mem_range.mpr n.isLt) hn
        have hle : Y⁻¹ * Drawing.weightMean (fun u : Fin U => weight (A + n.val) u) ≤ 2 / Y := by
          calc Y⁻¹ * Drawing.weightMean (fun u : Fin U => weight (A + n.val) u)
              ≤ Y⁻¹ * 2 := mul_le_mul_of_nonneg_left hmw (inv_pos.mpr hY).le
            _ = 2 / Y := by ring
        exact mul_le_mul_of_nonneg_right hle hsumNonneg
    apply hboundN.trans_eq
    have hexch :
        ∑ n : Fin L, (2 / Y) *
            ((∑ x : Fin (localOuterLength N),
              if arc'.contains (retainedPhase label (A + (x.val : ℤ) + (n.val : ℤ)))
              then (1 : ℝ) else 0) / (localOuterLength N : ℝ)) =
        (2 / (localOuterLength N : ℝ)) * ∑ x : Fin (localOuterLength N),
          ((∑ n : Fin L,
            if arc'.contains (retainedPhase label (A + (x.val : ℤ) + (n.val : ℤ)))
            then (1 : ℝ) else 0) / Y) := by
      simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro n _
      ring
    rw [hexch]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, Finset.filter_mem_eq_inter, Finset.univ_inter, nsmul_eq_mul,
      mul_one]
  have harcSum :
      (2 / (localOuterLength N : ℝ)) * ∑ x : Fin (localOuterLength N),
        ((Finset.univ.filter (fun n : Fin L =>
          arc'.contains (retainedPhase label (A + (x.val : ℤ) + (n.val : ℤ))))).card : ℝ) / Y ≤
      4 * arc.length + 8 * err + 2 * arcErr := by
    have hZr : (localOuterLength N : ℝ) ≠ 0 := by exact_mod_cast hZ.ne'
    have hEach (x : Fin (localOuterLength N)) :
        ((Finset.univ.filter (fun n : Fin L =>
          arc'.contains (retainedPhase label (A + (x.val : ℤ) + (n.val : ℤ))))).card : ℝ) / Y ≤
          2 * arc.length + 4 * err + arcErr := by
      have hh := harc label hlabel hne x arc'
      have hlen := circleArcEnlarge_length_le arc herr
      nlinarith [hh, hlen]
    calc (2 / (localOuterLength N : ℝ)) * ∑ x : Fin (localOuterLength N), _
        ≤ (2 / (localOuterLength N : ℝ)) * ∑ _x : Fin (localOuterLength N),
            (2 * arc.length + 4 * err + arcErr) := by
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => hEach x))
            (by positivity)
      _ = 2 * (2 * arc.length + 4 * err + arcErr) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hZr]
      _ = 4 * arc.length + 8 * err + 2 * arcErr := by ring
  calc _ ≤ _ := hpoint
    _ ≤ _ := hcollapse
    _ ≤ 4 * arc.length + (8 * err + 2 * arcErr) := by linarith [harcSum]
    _ ≤ fixed.offsetBound * arc.length +
        fixed.offsetBound * ((localRadix fixed epsilon N : ℝ) ^ 3)⁻¹ :=
        add_le_add (mul_le_mul_of_nonneg_right hoffset4 arc.length_nonneg) hbudget
    _ = fixed.offsetBound * (arc.length + ((localRadix fixed epsilon N : ℝ) ^ 3)⁻¹) := by ring

end OffsetTests

section FixedParametersAndBudgets

/-- Non-circular `LocalFixed` record for power transfer with `heightScale = 10`,
`massBound = 6`, `badBound = 1`, `offsetBound = 6`, and all retained positions in the
last group and selected base. -/
def powerLocalFixed (shape : LocalShape) (star : Fin shape.baseCount)
    (pos : Fin (shape.positionCount star)) (windowLen : ℝ) (hwin : 11 < windowLen) :
    LocalFixed shape where
  heightScale := fun _ => 10
  heightScale_pos := fun _ => by norm_num
  windowLength := windowLen
  windowLength_large := fun _ => by linarith
  testPower := 1 / 10
  testPower_pos := by norm_num
  testPower_le := le_rfl
  reference := (⟨shape.groups - 1, by rcases shape.groups_one_or_two with h | h <;> omega⟩, ⟨star, pos⟩)
  reference_last_group := by rcases shape.groups_one_or_two with h | h <;> simp [h]
  retained := Finset.univ.filter (fun label : LocalLabel shape =>
    label.1 = ⟨shape.groups - 1, by rcases shape.groups_one_or_two with h | h <;> omega⟩ ∧
    label.2.1 = star)
  reference_mem := by simp
  retained_group_base := fun label hlabel => (Finset.mem_filter.mp hlabel).2
  massBound := 6
  massBound_pos := by norm_num
  badBound := 1
  badBound_pos := by norm_num
  offsetBound := 6
  offsetBound_pos := by norm_num

theorem powerLocalFixed_heightScale (shape : LocalShape) (star : Fin shape.baseCount)
    (pos : Fin (shape.positionCount star)) (windowLen : ℝ) (hwin : 11 < windowLen)
    (a : Fin shape.baseCount) :
    (powerLocalFixed shape star pos windowLen hwin).heightScale a = 10 := rfl

theorem powerLocalFixed_reference (shape : LocalShape) (star : Fin shape.baseCount)
    (pos : Fin (shape.positionCount star)) (windowLen : ℝ) (hwin : 11 < windowLen) :
    (powerLocalFixed shape star pos windowLen hwin).reference.2.1 = star := rfl

theorem powerLocalFixed_mem_retained {shape : LocalShape} {star : Fin shape.baseCount}
    {pos : Fin (shape.positionCount star)} {windowLen : ℝ} {hwin : 11 < windowLen}
    (label : LocalLabel shape)
    (hg : label.1 = (powerLocalFixed shape star pos windowLen hwin).reference.1)
    (hb : label.2.1 = (powerLocalFixed shape star pos windowLen hwin).reference.2.1) :
    label ∈ (powerLocalFixed shape star pos windowLen hwin).retained := by
  simp only [powerLocalFixed, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
  exact ⟨hg, hb⟩

/-- Paper: `b:sp-powerscales`. Eventually in `N`, all grid radices, moduli, heights,
inner and outer lengths satisfy the exact bounds needed for Type-I and Type-II power
transfer. -/
theorem eventually_originalPowerModulus_bounds {shape : LocalShape}
    (fixed : LocalFixed shape) {epsilon targetExp : ℝ}
    (hepsilon : 0 < epsilon) (hepsCap : epsilon ≤ 1 / 1000000)
    (hheight : ∀ a, fixed.heightScale a = 10)
    (htarg : (powerTargetHeight (powerBaseSeparation shape.base fixed.reference.2.1) : ℝ) *
      epsilon ≤ targetExp) :
    ∀ᶠ N : ℝ in atTop,
      ∀ grid : LocalGrid fixed epsilon N,
        (∀ a, grid.lowerHeight a =
          ceilingHeight (localBaseRadix fixed epsilon N a) N (fixed.heightScale a)) →
        grid.retainedHeight =
          powerTargetHeight (powerBaseSeparation shape.base fixed.reference.2.1) →
        grid.commonModulus = originalPowerModulus fixed epsilon N →
        1 < N ∧
        (∀ a, 2 ≤ localBaseRadix fixed epsilon N a) ∧
        4 ≤ localRadix fixed epsilon N ∧
        N ^ (epsilon / 2) ≤ (localRadix fixed epsilon N : ℝ) ∧
        (localRadix fixed epsilon N : ℝ) ≤ N ^ epsilon ∧
        1 ≤ localOuterLength N ∧ (localOuterLength N : ℝ) ≤ N ^ (2 : ℕ) ∧
        1 ≤ localInnerLength fixed epsilon N ∧
        (localInnerLength fixed epsilon N : ℝ) ≤ N ∧
        1 ≤ grid.commonModulus ∧
        (grid.commonModulus : ℝ) ≤ N ^ ((11 * shape.baseCount : ℕ) : ℝ) ∧
        (grid.targetModulus : ℝ) ≤ N ^ targetExp ∧
        ∀ a, N ^ fixed.windowLength ≤
          (localBaseRadix fixed epsilon N a : ℝ) ^ localUpperHeight fixed epsilon N a := by
  let D := powerTargetHeight (powerBaseSeparation shape.base fixed.reference.2.1)
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    eventual_family_radix_bounds shape.base shape.base_ge_two fixed.reference.2.1 hepsilon]
    with N hN1 hrad
  intro grid hlower hret hcom
  have hNpos : 0 < N := zero_lt_one.trans hN1
  have hN0 : 0 ≤ N := hNpos.le
  have hQa (a) : 2 ≤ localBaseRadix fixed epsilon N a := by
    rw [localBaseRadix_eq_repeated]
    have := (hrad a).2.2.1
    omega
  have hQaLe (a) : (localBaseRadix fixed epsilon N a : ℝ) ≤ N ^ epsilon := by
    rw [localBaseRadix_eq_repeated]
    exact (hrad a).2.1
  have hQref4 : 4 ≤ localRadix fixed epsilon N := by
    rw [localRadix_eq_selected, ← repeatedRadix_selected (shape.base_ge_two _)]
    exact (hrad fixed.reference.2.1).2.2.1
  have hQrefLo : N ^ (epsilon / 2) ≤ (localRadix fixed epsilon N : ℝ) := by
    rw [localRadix_eq_selected, ← repeatedRadix_selected (shape.base_ge_two _)]
    exact (hrad fixed.reference.2.1).1
  have hQrefHi : (localRadix fixed epsilon N : ℝ) ≤ N ^ epsilon := by
    rw [localRadix_eq_selected, ← repeatedRadix_selected (shape.base_ge_two _)]
    exact (hrad fixed.reference.2.1).2.1
  have hOuter1 : 1 ≤ localOuterLength N := by
    unfold localOuterLength
    have hN2 : 1 ≤ N ^ 2 := by nlinarith
    have hfl : 1 ≤ ⌊N ^ 2⌋ := Int.le_floor.mpr (by simpa using hN2)
    omega
  have hOuterHi : (localOuterLength N : ℝ) ≤ N ^ (2 : ℕ) := by
    unfold localOuterLength
    have hnonneg : 0 ≤ ⌊N ^ 2⌋ := Int.floor_nonneg.mpr (by positivity)
    change ((⌊N ^ 2⌋.toNat : ℕ) : ℝ) ≤ N ^ (2 : ℕ)
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnonneg]
    exact Int.floor_le _
  have hInner1 : 1 ≤ localInnerLength fixed epsilon N := by
    change 1 ≤ localRadix fixed epsilon N ^ 300
    exact Nat.pow_pos (by omega)
  have hInnerHi : (localInnerLength fixed epsilon N : ℝ) ≤ N := by
    change ((localRadix fixed epsilon N ^ 300 : ℕ) : ℝ) ≤ N
    rw [Nat.cast_pow]
    calc (localRadix fixed epsilon N : ℝ) ^ 300
        ≤ (N ^ epsilon) ^ 300 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQrefHi _
      _ = N ^ (300 * epsilon) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN0]
          congr 1; push_cast; ring
      _ ≤ N ^ (1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le hN1.le
          linarith
      _ = N := Real.rpow_one N
  have hCom1 : 1 ≤ grid.commonModulus := grid.commonModulus_pos
  have hComHi : (grid.commonModulus : ℝ) ≤ N ^ ((11 * shape.baseCount : ℕ) : ℝ) := by
    rw [hcom]
    unfold originalPowerModulus
    rw [Nat.cast_prod]
    have hfactor (a : Fin shape.baseCount) :
        ((localBaseRadix fixed epsilon N a ^
          ceilingHeight (localBaseRadix fixed epsilon N a) N (fixed.heightScale a) : ℕ) : ℝ) ≤
          N ^ (11 : ℝ) := by
      have hcb := (ceilingHeight_bounds (hQa a) hN1.le (fixed.heightScale_pos a).le).2
      rw [hheight a] at hcb
      have hQpos : (1 : ℝ) < (localBaseRadix fixed epsilon N a : ℝ) := by
        exact_mod_cast (by have := hQa a; omega : 1 < localBaseRadix fixed epsilon N a)
      have hQ0 : 0 < (localBaseRadix fixed epsilon N a : ℝ) := zero_lt_one.trans hQpos
      have hlogQ0 : Real.log (localBaseRadix fixed epsilon N a : ℝ) ≠ 0 :=
        (Real.log_pos hQpos).ne'
      have hpow10 :
          (localBaseRadix fixed epsilon N a : ℝ) ^
            (10 * Real.logb (localBaseRadix fixed epsilon N a : ℝ) N) = N ^ (10 : ℝ) := by
        rw [Real.rpow_def_of_pos hQ0, Real.rpow_def_of_pos hNpos, Real.logb]
        congr 1
        field_simp [hlogQ0]
      have hrp :
          ((localBaseRadix fixed epsilon N a : ℝ) ^
            ceilingHeight (localBaseRadix fixed epsilon N a) N 10 : ℝ) =
          (localBaseRadix fixed epsilon N a : ℝ) ^
            ((ceilingHeight (localBaseRadix fixed epsilon N a) N 10 : ℕ) : ℝ) :=
        (Real.rpow_natCast _ _).symm
      rw [hheight a, Nat.cast_pow, hrp]
      calc (localBaseRadix fixed epsilon N a : ℝ) ^
            ((ceilingHeight (localBaseRadix fixed epsilon N a) N 10 : ℕ) : ℝ)
          ≤ (localBaseRadix fixed epsilon N a : ℝ) ^
              (10 * Real.logb (localBaseRadix fixed epsilon N a : ℝ) N + 1) := by
            exact Real.rpow_le_rpow_of_exponent_le hQpos.le hcb.le
        _ = (localBaseRadix fixed epsilon N a : ℝ) ^
              (10 * Real.logb (localBaseRadix fixed epsilon N a : ℝ) N) *
              (localBaseRadix fixed epsilon N a : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_add hQ0]
        _ = N ^ (10 : ℝ) * (localBaseRadix fixed epsilon N a : ℝ) := by
            rw [hpow10, Real.rpow_one]
        _ ≤ N ^ (10 : ℝ) * N ^ epsilon :=
            mul_le_mul_of_nonneg_left (hQaLe a) (Real.rpow_nonneg hN0 _)
        _ ≤ N ^ (10 : ℝ) * N ^ (1 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith))
              (Real.rpow_nonneg hN0 _)
        _ = N ^ (11 : ℝ) := by
            rw [← Real.rpow_add hNpos]; norm_num
    calc ∏ a : Fin shape.baseCount,
          ((localBaseRadix fixed epsilon N a ^
            ceilingHeight (localBaseRadix fixed epsilon N a) N (fixed.heightScale a) : ℕ) : ℝ)
        ≤ ∏ _a : Fin shape.baseCount, N ^ (11 : ℝ) := by
          apply Finset.prod_le_prod₀
          · intro a _; exact Nat.cast_nonneg _
          · intro a _; exact hfactor a
      _ = (N ^ (11 : ℝ)) ^ shape.baseCount := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = N ^ ((11 * shape.baseCount : ℕ) : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN0]
          congr 1; push_cast; ring
  have hTarg : (grid.targetModulus : ℝ) ≤ N ^ targetExp := by
    change ((localRadix fixed epsilon N ^ grid.retainedHeight : ℕ) : ℝ) ≤ N ^ targetExp
    rw [hret, Nat.cast_pow]
    calc (localRadix fixed epsilon N : ℝ) ^ D
        ≤ (N ^ epsilon) ^ D := pow_le_pow_left₀ (Nat.cast_nonneg _) hQrefHi _
      _ = N ^ ((D : ℝ) * epsilon) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN0, mul_comm epsilon (D : ℝ)]
      _ ≤ N ^ targetExp := Real.rpow_le_rpow_of_exponent_le hN1.le htarg
  have hUp (a : Fin shape.baseCount) :
      N ^ fixed.windowLength ≤
        (localBaseRadix fixed epsilon N a : ℝ) ^ localUpperHeight fixed epsilon N a := by
    have hQaPos : (0 : ℝ) < localBaseRadix fixed epsilon N a :=
      by exact_mod_cast (by have := hQa a; omega : 0 < localBaseRadix fixed epsilon N a)
    have hQa1 : (1 : ℝ) < localBaseRadix fixed epsilon N a :=
      by exact_mod_cast (by have := hQa a; omega : 1 < localBaseRadix fixed epsilon N a)
    have hlogQ : 0 < Real.log (localBaseRadix fixed epsilon N a : ℝ) := Real.log_pos hQa1
    have hwinPos : 0 ≤ fixed.windowLength :=
      by linarith [fixed.heightScale_pos a, fixed.windowLength_large a]
    have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1.le
    have hup : fixed.windowLength * (Real.log N / Real.log (localBaseRadix fixed epsilon N a : ℝ)) ≤
        (localUpperHeight fixed epsilon N a : ℝ) := by
      unfold localUpperHeight
      have hnonneg : 0 ≤ fixed.windowLength *
          (Real.log N / Real.log (localBaseRadix fixed epsilon N a : ℝ)) := by positivity
      exact (Int.le_ceil _).trans (by
        exact_mod_cast (Int.toNat_of_nonneg (Int.ceil_nonneg hnonneg)).ge)
    have hlogEq : fixed.windowLength * Real.log N ≤
        (localUpperHeight fixed epsilon N a : ℝ) * Real.log (localBaseRadix fixed epsilon N a : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hup hlogQ.le
      calc fixed.windowLength * Real.log N
          = fixed.windowLength * (Real.log N / Real.log (localBaseRadix fixed epsilon N a : ℝ)) *
              Real.log (localBaseRadix fixed epsilon N a : ℝ) := by
            field_simp [hlogQ.ne']
        _ ≤ _ := hm
    rw [Real.rpow_def_of_pos hNpos, ← Real.rpow_natCast, Real.rpow_def_of_pos hQaPos]
    exact Real.exp_le_exp.mpr (by simpa only [mul_comm] using hlogEq)
  exact ⟨hN1, hQa, hQref4, hQrefLo, hQrefHi, hOuter1, hOuterHi, hInner1, hInnerHi,
    hCom1, hComHi, hTarg, hUp⟩

/-- Paper: `b:sp-pbox`, `b:sp-powerscales`. Whenever `r_wt ≥ max r_deg baseCount`,
`1 ≤ r_wt`, and `modulus ≤ N ^ (11 * baseCount + 1)`, the universal lower radius bound
`N ^ (-(weightH r_wt * r_wt : ℕ))` is at most every power-row radius
`N ^ (-10 * j) / modulus`. -/
theorem power_weightH_radius_lower {N modulus : ℝ} (hN : 1 ≤ N)
    (hmodPos : 0 < modulus) {baseCount r_deg r_wt j : ℕ}
    (hr : 1 ≤ r_wt) (hrDeg : r_deg ≤ r_wt) (hrBase : baseCount ≤ r_wt)
    (hj : j ≤ r_deg) (hmodUpper : modulus ≤ N ^ ((11 * baseCount + 1 : ℕ) : ℝ)) :
    N ^ (-(weightH r_wt * r_wt : ℕ) : ℝ) ≤
      N ^ (-((10 * j : ℕ) : ℝ)) / modulus := by
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hmodInv : (N ^ ((11 * baseCount + 1 : ℕ) : ℝ))⁻¹ ≤ modulus⁻¹ :=
    inv_anti₀ hmodPos hmodUpper
  have hpow2 : 1 ≤ 2 ^ r_wt := Nat.one_le_pow _ _ (by decide)
  have hwtH : 1000 * r_wt ^ 3 ≤ weightH r_wt := by
    unfold weightH weightC
    have hmul : 1 ≤ 10 ^ 6 * 2 ^ r_wt :=
      calc 1 = 1 * 1 := by decide
        _ ≤ 10 ^ 6 * 2 ^ r_wt := Nat.mul_le_mul (by norm_num) hpow2
    calc 1000 * r_wt ^ 3 = 1000 * (1 * r_wt ^ 3) := by ring
      _ ≤ 1000 * ((10 ^ 6 * 2 ^ r_wt) * r_wt ^ 3) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hmul)
      _ = 1000 * (10 ^ 6 * r_wt ^ 3 * 2 ^ r_wt) := by ring
  have hexpNat : 10 * j + (11 * baseCount + 1) ≤ weightH r_wt * r_wt := by
    have h1 : 10 * j ≤ 10 * r_wt := by omega
    have h2 : 11 * baseCount + 1 ≤ 11 * r_wt + 1 := by omega
    have h3 : r_wt ^ 2 ≥ r_wt := Nat.le_self_pow (by decide : 2 ≠ 0) r_wt
    have h4 : 1000 * r_wt ^ 4 ≤ weightH r_wt * r_wt := by
      calc 1000 * r_wt ^ 4 = (1000 * r_wt ^ 3) * r_wt := by ring
        _ ≤ weightH r_wt * r_wt := Nat.mul_le_mul_right _ hwtH
    have h5 : r_wt ≤ r_wt ^ 4 := Nat.le_self_pow (by decide : 4 ≠ 0) r_wt
    nlinarith
  have hexp : -(weightH r_wt * r_wt : ℕ) ≤ -((10 * j + (11 * baseCount + 1) : ℕ) : ℝ) := by
    have hle : ((10 * j + (11 * baseCount + 1) : ℕ) : ℝ) ≤ ((weightH r_wt * r_wt : ℕ) : ℝ) := by
      exact_mod_cast hexpNat
    linarith
  calc N ^ (-(weightH r_wt * r_wt : ℕ) : ℝ)
      ≤ N ^ (-((10 * j + (11 * baseCount + 1) : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hN hexp
    _ = N ^ (-((10 * j : ℕ) : ℝ)) * (N ^ ((11 * baseCount + 1 : ℕ) : ℝ))⁻¹ := by
        rw [← Real.rpow_neg (zero_le_one.trans hN), ← Real.rpow_add hNpos]
        congr 1; push_cast; ring
    _ ≤ N ^ (-((10 * j : ℕ) : ℝ)) * modulus⁻¹ :=
        mul_le_mul_of_nonneg_left hmodInv (Real.rpow_nonneg (zero_le_one.trans hN) _)
    _ = N ^ (-((10 * j : ℕ) : ℝ)) / modulus := by rw [div_eq_mul_inv]

/-- Transport `Transfer.RowNonresonance` along any finite equivalence. -/
theorem rowNonresonance_equiv {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (e : κ₁ ≃ κ₂) {value₁ : κ₁ → ℝ} {value₂ : κ₂ → ℝ}
    (hval : ∀ a, value₁ a = value₂ (e a)) {bound gap : ℝ}
    (h : Transfer.RowNonresonance value₁ bound gap) :
    Transfer.RowNonresonance value₂ bound gap := by
  intro f₂ hf₂ hbd₂
  let f₁ : κ₁ → ℤ := fun a => f₂ (e a)
  have hf₁ : f₁ ≠ 0 := by
    intro h0
    apply hf₂
    funext b
    simpa [f₁] using congrFun h0 (e.symm b)
  have hbd₁ (a : κ₁) : |(f₁ a : ℝ)| ≤ bound := hbd₂ (e a)
  have h1 := h f₁ hf₁ hbd₁
  have hsum : ∑ a : κ₁, (f₁ a : ℝ) * value₁ a = ∑ b : κ₂, (f₂ b : ℝ) * value₂ b := by
    rw [← e.sum_comp (fun b => (f₂ b : ℝ) * value₂ b)]
    apply Finset.sum_congr rfl
    intro a _
    simp [f₁, hval a]
  rwa [← hsum]

/-- Extract `Drawing.weightMean ≤ 2` from `Transfer.eventually_paper_weight_means`
for original `Fin U` draws `(1 + u.val)`. -/
theorem weightMean_drawWeight_le_two {ι κ : Type*} [Fintype ι] [Fintype κ]
    (data : RowCoordinates ι κ) (radius : ι → ℝ) (value : κ → ℝ) (target : ι → ℝ)
    {U : ℕ} (hU : 0 < U) {N G : ℝ} (hN : 2 ≤ N) (hG : 1 / 10 ≤ G)
    (hmean : ‖intervalMean 1 U
      (fun u => (data.weight radius value target u : ℂ)) - 1‖ ≤ 2 * N ^ (-(10 * G))) :
    Drawing.weightMean (fun u : Fin U => data.weight radius value target (1 + u.val)) ≤ 2 := by
  letI : Nonempty (Fin U) := ⟨⟨0, hU⟩⟩
  letI : NeZero U := ⟨hU.ne'⟩
  have herr := data.drawWeight_mean_error (ν := Unit) radius (fun _ => value) (fun _ => target)
    (U := U) (FiniteLaw.uniform Unit) 0
  have heq : ((FiniteLaw.uniform (Fin U)).prod (FiniteLaw.uniform Unit)).real
      (data.drawWeight radius (fun _ => value) (fun _ => target) 0) =
      Drawing.weightMean (fun u : Fin U => data.weight radius value target (1 + u.val)) := by
    rw [FiniteLaw.prod_real]
    simp only [RowCoordinates.drawWeight, FiniteLaw.real_const, FiniteLaw.uniform_real,
      Fintype.card_fin, Drawing.weightMean]
  rw [heq] at herr
  have herr' : |Drawing.weightMean (fun u : Fin U =>
      data.weight radius value target (1 + u.val)) - 1| ≤ 2 * N ^ (-(10 * G)) := by
    simpa only [herr] using hmean
  have hN0 : 0 ≤ N := by linarith
  have hexp : (1 : ℝ) ≤ 10 * G := by linarith
  have hp1 : (2 : ℝ) ≤ N ^ (10 * G) := by
    calc (2 : ℝ) ≤ N := hN
      _ = N ^ (1 : ℝ) := (Real.rpow_one N).symm
      _ ≤ N ^ (10 * G) := Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
  have h1 : 2 * N ^ (-(10 * G)) ≤ 1 := by
    rw [Real.rpow_neg hN0, mul_inv_le_iff₀ (by positivity)]
    linarith
  have h2 := (le_abs_self _).trans (herr'.trans h1)
  linarith

end FixedParametersAndBudgets

end GelfondSarnak.PowerTransfer
