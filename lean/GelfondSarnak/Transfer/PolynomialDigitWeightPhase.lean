module

public import GelfondSarnak.Transfer.GlobalPhaseIdentity
public import GelfondSarnak.Transfer.PolynomialMergedEnumeration

@[expose] public section

/-! # Exact global phases for arbitrary strongly additive digit weights

This is the algebraic interface used after actual dependent-base merging.
It keeps the original common zero extension and the twist at each actual
multiplicative argument. General merged digit weights are never replaced
by scalar frequencies.
-/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators ComplexConjugate

namespace GelfondSarnak.Transfer
open Targets Local

/-- A digit weight at every actual base-position label. -/
abbrev GlobalDigitWeight (data : GlobalData) :=
  (a : Fin data.bases.count) → Fin (data.positionCount a) → ℕ → ℝ

/-- The literal weighted global phase with its original common zero extension. -/
def digitWeightGlobalPhase (data : GlobalData) (input : ℝ → ℝ)
    (positions : GlobalPosition data) (weights : GlobalDigitWeight data)
    (twist : Polynomial ℝ) (n : ℕ) : ℂ :=
  if ∀ (a : Fin data.bases.count) (j : Fin (data.positionCount a)),
      nonnegativeArgument input (n + positions a j) then
    e (twist.eval (n : ℝ)) *
      ∏ label : OriginalMergeLabel data,
        digitCharacter (data.bases.base label.1) (weights label.1 label.2)
          (Int.floor (input ((n + positions label.1 label.2 : ℕ) : ℝ))).toNat
  else 0

/-- Paper: b:sp-pol, b:digital-estimate. The actual weighted global
phase is bounded before any arithmetic weight or interval cutoff is used. -/
theorem norm_digitWeightGlobalPhase_le_one (data : GlobalData) (input : ℝ → ℝ)
    (positions : GlobalPosition data) (weights : GlobalDigitWeight data)
    (twist : Polynomial ℝ) (n : ℕ) :
    ‖digitWeightGlobalPhase data input positions weights twist n‖ ≤ 1 := by
  unfold digitWeightGlobalPhase
  split_ifs
  · simp only [norm_mul, norm_e, norm_prod, norm_digitCharacter,
      Finset.prod_const_one, mul_one, le_refl]
  · simp

/-- Paper: b:digital-estimate. Scalar frequencies specialize the weighted phase to the
global phase. -/
theorem digitWeightGlobalPhase_scalar (data : GlobalData) (input : ℝ → ℝ)
    (positions : GlobalPosition data) (frequency : GlobalFrequency data)
    (twist : Polynomial ℝ) (n : ℕ) :
    digitWeightGlobalPhase data input positions
      (fun a j digit => frequency a j * (digit : ℝ)) twist n =
      globalPhase data input positions frequency twist n :=
  (globalPhase_eq_digitProduct data input positions frequency twist n).symm

/-- Paper: b:sp-pol, b:sp-I, b:sp-II, b:mb-blockidentity. For one
or two original groups, the signed phase with arbitrary digit weights
is precisely the product of the original weighted global phases. -/
theorem originalPolynomialPhase_eq_digitWeightGlobalPhase_product (data : GlobalData)
    (degree groups : ℕ) (hdegree : 1 ≤ degree) (hgroups : groups = 1 ∨ groups = 2)
    (P : Polynomial ℝ) (positions : GlobalPosition data) (weights : GlobalDigitWeight data)
    (twist : Polynomial ℝ) (multiplier : Fin groups → ℕ) (n : ℕ) :
    originalPolynomialPhase (globalLocalShape data degree groups hdegree hgroups) P weights
      (fun group => (multiplier group : ℝ))
      (fun label => (positions label.2.1 label.2.2 : ℝ)) twist (n : ℝ) =
      ∏ group : Fin groups,
        conjugatePow group.val
          (digitWeightGlobalPhase data P.eval positions weights twist (multiplier group * n)) := by
  let good (group : Fin groups) : Prop :=
    ∀ (a : Fin data.bases.count) (j : Fin (data.positionCount a)),
      nonnegativeArgument P.eval (multiplier group * n + positions a j)
  have hguard : (∀ label : LocalLabel (globalLocalShape data degree groups hdegree hgroups),
      0 ≤ Int.floor (P.eval ((multiplier label.1 : ℝ) * (n : ℝ) +
        (positions label.2.1 label.2.2 : ℝ)))) ↔ ∀ group, good group := by
    constructor
    · intro h group a j
      simpa only [nonnegativeArgument, Nat.cast_add, Nat.cast_mul] using h (group, ⟨a, j⟩)
    · intro h label
      simpa only [nonnegativeArgument, Nat.cast_add, Nat.cast_mul] using
        h label.1 label.2.1 label.2.2
  by_cases hall : ∀ group, good group
  · unfold originalPolynomialPhase
    rw [if_pos (hguard.mpr hall), e_sum, Fintype.prod_prod_type]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro group _
    rw [digitWeightGlobalPhase, if_pos (hall group), conjugatePow_mul,
      conjugatePow_prod, conjugatePow_e]
    simp only [globalLocalShape, Nat.cast_mul, Nat.cast_add]
    rfl
  · unfold originalPolynomialPhase
    rw [if_neg (fun h => hall (hguard.mp h))]
    obtain ⟨group, hgroup⟩ := not_forall.mp hall
    symm
    apply Finset.prod_eq_zero_iff.mpr
    refine ⟨group, Finset.mem_univ _, ?_⟩
    rw [digitWeightGlobalPhase, if_neg hgroup, conjugatePow_zero]

/-- Paper: b:sp-I, b:mb-blockidentity. The original one-group
digit-weight phase is evaluated at the unchanged multiplicative input. -/
theorem originalPolynomialPhase_eq_digitWeightGlobalPhase_typeI (data : GlobalData)
    (degree : ℕ) (hdegree : 1 ≤ degree) (P : Polynomial ℝ)
    (positions : GlobalPosition data) (weights : GlobalDigitWeight data)
    (twist : Polynomial ℝ) (multiplier n : ℕ) :
    originalPolynomialPhase (globalLocalShape data degree 1 hdegree (Or.inl rfl)) P weights
      (fun _ => (multiplier : ℝ))
      (fun label => (positions label.2.1 label.2.2 : ℝ)) twist (n : ℝ) =
      digitWeightGlobalPhase data P.eval positions weights twist (multiplier * n) := by
  simpa only [Fin.prod_univ_one, Fin.val_zero, conjugatePow] using
    originalPolynomialPhase_eq_digitWeightGlobalPhase_product
      data degree 1 hdegree (Or.inl rfl) P positions weights twist (fun _ => multiplier) n

/-- Paper: b:sp-II, b:mb-blockidentity. The actual two-group
digit-weight phase is the original pair correlation, including both guards. -/
theorem originalPolynomialPhase_eq_digitWeightGlobalPhase_typeII (data : GlobalData)
    (degree : ℕ) (hdegree : 1 ≤ degree) (P : Polynomial ℝ)
    (positions : GlobalPosition data) (weights : GlobalDigitWeight data)
    (twist : Polynomial ℝ) (multiplier : Fin 2 → ℕ) (n : ℕ) :
    originalPolynomialPhase (globalLocalShape data degree 2 hdegree (Or.inr rfl)) P weights
      (fun group => (multiplier group : ℝ))
      (fun label => (positions label.2.1 label.2.2 : ℝ)) twist (n : ℝ) =
      digitWeightGlobalPhase data P.eval positions weights twist (multiplier 0 * n) *
        conj (digitWeightGlobalPhase data P.eval positions weights twist (multiplier 1 * n)) := by
  simpa only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, conjugatePow] using
    originalPolynomialPhase_eq_digitWeightGlobalPhase_product
      data degree 2 hdegree (Or.inr rfl) P positions weights twist multiplier n

/-- Paper: b:mb-class, b:mb-blockidentity. The actual enumerated
merged phase is the weighted global phase of exactly those merged data. -/
theorem mergedGlobalDigitPhase_eq_digitWeightGlobalPhase (data : GlobalData)
    (classBases : DistinctBases) (classOf : Fin data.bases.count → Fin classBases.count)
    (hclass : Function.Surjective classOf) (positions : GlobalPosition data)
    (frequency : GlobalFrequency data) (input : ℝ → ℝ) (twist : Polynomial ℝ) (n : ℕ) :
    mergedGlobalDigitPhase data classBases classOf hclass positions frequency input twist n =
      digitWeightGlobalPhase (mergedGlobalData data classBases classOf hclass positions) input
        (mergedGlobalPositions data classBases classOf hclass positions)
        (mergedGlobalDigitWeight data classBases classOf hclass positions frequency) twist n := by
  dsimp only [mergedGlobalDigitPhase, digitWeightGlobalPhase]
  simp only [OriginalMergeLabel, Sigma.forall]

/-- Paper: b:mb-class, b:mb-blockidentity, b:digital-estimate. The original phase is exactly
the general digit-weight phase on the genuine merged configuration; this is the phase needed
by both transfers. -/
theorem globalPhase_eq_mergedDigitWeightGlobalPhase (data : GlobalData)
    (classBases : DistinctBases) (classOf : Fin data.bases.count → Fin classBases.count)
    (hclass : Function.Surjective classOf) (positions : GlobalPosition data)
    (frequency : GlobalFrequency data) (blockLength : Fin data.bases.count → ℕ)
    (hblock : ∀ a, 1 ≤ blockLength a)
    (hradix : ∀ a, classBases.base (classOf a) = data.bases.base a ^ blockLength a)
    (input : ℝ → ℝ) (twist : Polynomial ℝ) (n : ℕ) :
    globalPhase data input positions frequency twist n =
      digitWeightGlobalPhase (mergedGlobalData data classBases classOf hclass positions) input
        (mergedGlobalPositions data classBases classOf hclass positions)
        (mergedGlobalDigitWeight data classBases classOf hclass positions frequency) twist n :=
  (globalPhase_eq_mergedGlobalDigitPhase data classBases classOf hclass positions frequency
    blockLength hblock hradix input twist n).trans
      (mergedGlobalDigitPhase_eq_digitWeightGlobalPhase data classBases classOf hclass
        positions frequency input twist n)

end GelfondSarnak.Transfer
