module

public import GelfondSarnak.Parameters.InputCausality
public import GelfondSarnak.Local.ActualSubtrees

@[expose] public section

/-! # The literal ordered insertion of the actual selected children -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Local

open Classical Parameters Targets
open scoped BigOperators

/-- After processing parents strictly before `k`, exactly their children have been inserted. -/
def partialTreeTranslation {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (x : ℕ → ℤ) (k : ℕ) : ℤ :=
  x 0 + ∑ i : Fin (parameterTree fixed).created.length,
    if (treeNode fixed i).parent < k then
      (actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length (i.val + 1) : ℤ) *
        x (i.val + 1) else 0

/-- The coordinate coefficient is one at the root and the actual selected step elsewhere. -/
def insertionCoordinateStep {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (x : ℕ → ℤ) (k : ℕ) : ℤ :=
  if k = 0 then 1 else
    (actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length k : ℤ)

/-- The actual new children shift their parent's coordinate. The extra `R₀` occurs only at the root.
-/
def insertionShift {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (x : ℕ → ℤ) (k : ℕ) : ℤ :=
  (if k = 0 then (datum.returnModulus : ℤ) else 1) *
    ∑ i : Fin (parameterTree fixed).created.length,
      if (treeNode fixed i).parent = k then
        (actualTreeMultiplier fixed hs grid datum x i : ℤ) * x (i.val + 1) else 0

/-- Paper: b:sp-subs. Before the root is processed the argument is exactly the original integer
input. -/
@[simp] theorem partialTreeTranslation_zero {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (x : ℕ → ℤ) :
    partialTreeTranslation fixed hs grid datum x 0 = x 0 := by
  simp [partialTreeTranslation]

/-- Paper: b:sp-subs. After every actual internal parent is processed the argument is precisely the
full original translation `X'`. -/
theorem partialTreeTranslation_final {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (x : ℕ → ℤ) :
    partialTreeTranslation fixed hs grid datum x ((parameterTree fixed).processed.length + 1) =
      actualTreeTranslation fixed hs grid datum x := by
  unfold partialTreeTranslation actualTreeTranslation
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [if_pos (by have := parameterTree_parent_processed_bound fixed (u := treeNode fixed i) (List.get_mem _ _); omega)]

/-- Paper: b:sp-subs. An already inserted coefficient cannot change when the current parent's
coordinate changes. -/
theorem insertedStep_update {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (x : ℕ → ℤ) (k : ℕ) (z : ℤ)
    (i : Fin (parameterTree fixed).created.length) (hi : (treeNode fixed i).parent ≤ k) :
    actualTreeSteps fixed hs grid datum (Function.update x k z)
        (parameterTree fixed).created.length (i.val + 1) =
      actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length (i.val + 1) := by
  apply actualTreeSteps_final_input_congr fixed hs grid datum (Function.update x k z) x i
  intro j hj
  exact Function.update_of_ne (by omega : j ≠ k) _ _

/-- Paper: b:sp-subs. The newly inserted shift is exactly independent of its own parent coordinate.
-/
theorem insertionShift_update {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (x : ℕ → ℤ) (k : ℕ) (z : ℤ) :
    insertionShift fixed hs grid datum (Function.update x k z) k =
      insertionShift fixed hs grid datum x k := by
  unfold insertionShift
  apply congrArg (fun t : ℤ => (if k = 0 then (datum.returnModulus : ℤ) else 1) * t)
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with hi
  · have hm := actualTreeMultiplier_input_congr fixed hs grid datum
      (Function.update x k z) x i (by
        intro j hj
        exact Function.update_of_ne (by omega : j ≠ k) _ _)
    rw [hm, Function.update_of_ne (by have := (treeCausalPlan fixed hs).parent_le i; change (treeNode fixed i).parent ≤ i.val at this; omega : i.val + 1 ≠ k)]
  · rfl

/-- Paper: b:sp-subs. One actual insertion adds exactly the parent step times the new coordinate
shift. -/
theorem partialTreeTranslation_succ {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (x : ℕ → ℤ) (k : ℕ) :
    partialTreeTranslation fixed hs grid datum x (k + 1) =
      partialTreeTranslation fixed hs grid datum x k +
        insertionCoordinateStep fixed hs grid datum x k * insertionShift fixed hs grid datum x k := by
  unfold partialTreeTranslation insertionCoordinateStep insertionShift
  simp only [Finset.mul_sum]
  rw [add_assoc, ← Finset.sum_add_distrib]
  apply congrArg (fun t : ℤ => x 0 + t)
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : (treeNode fixed i).parent < k
  · simp only [if_pos hi, if_pos (show (treeNode fixed i).parent < k + 1 by omega),
      if_neg (show (treeNode fixed i).parent ≠ k by omega), mul_zero, add_zero]
  · by_cases heq : (treeNode fixed i).parent = k
    · simp only [if_neg hi, if_pos heq, if_pos (show (treeNode fixed i).parent < k + 1 by omega), zero_add]
      rw [actualTreeSteps_final_parent_child, heq, Nat.cast_mul]
      by_cases hk : k = 0
      · rw [hk]
        simp only [ite_true, actualTreeSteps, causalSteps_root, one_mul]
        ring
      · simp only [if_neg hk, one_mul]
        ring
    · simp only [if_neg hi, if_neg heq,
        if_neg (show ¬ (treeNode fixed i).parent < k + 1 by omega), mul_zero, add_zero]

/-- Paper: b:sp-subs. With all siblings fixed, the partial argument is affine in the current parent
coordinate, with its true unchanged selected step. -/
theorem partialTreeTranslation_update {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (x : ℕ → ℤ) (k : ℕ) (z : ℤ)
    (hk : k ≤ (parameterTree fixed).processed.length) :
    partialTreeTranslation fixed hs grid datum (Function.update x k z) k =
      partialTreeTranslation fixed hs grid datum x k +
        insertionCoordinateStep fixed hs grid datum x k * (z - x k) := by
  by_cases hkzero : k = 0
  · subst k
    simp [insertionCoordinateStep]
  · have hcreated : (parameterTree fixed).processed.length ≤ (parameterTree fixed).created.length := by
      have h := congrArg List.length (parameterTree_queue_partition fixed)
      simp only [List.length_append, List.length_map] at h
      omega
    let j : Fin (parameterTree fixed).created.length := ⟨k - 1, by omega⟩
    have hj : j.val + 1 = k := by dsimp [j]; omega
    have hjparent : (treeNode fixed j).parent < k := by
      have h := (treeCausalPlan fixed hs).parent_le j
      change (treeNode fixed j).parent ≤ j.val at h
      omega
    have hsum :
        (∑ i : Fin (parameterTree fixed).created.length,
          if (treeNode fixed i).parent < k then
            (actualTreeSteps fixed hs grid datum (Function.update x k z)
              (parameterTree fixed).created.length (i.val + 1) : ℤ) *
              Function.update x k z (i.val + 1) else 0) =
        (∑ i : Fin (parameterTree fixed).created.length,
          if (treeNode fixed i).parent < k then
            (actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length (i.val + 1) : ℤ) *
              x (i.val + 1) else 0) +
        (actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length k : ℤ) * (z - x k) := by
      calc
        _ = ∑ i : Fin (parameterTree fixed).created.length,
            ((if (treeNode fixed i).parent < k then
              (actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length (i.val + 1) : ℤ) *
                x (i.val + 1) else 0) +
            if i = j then
              (actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length k : ℤ) * (z - x k)
            else 0) := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hij : i = j
          · subst i
            rw [if_pos hjparent, if_pos hjparent, if_pos rfl,
              insertedStep_update fixed hs grid datum x k z j hjparent.le, hj, Function.update_self]
            ring
          · rw [if_neg hij, add_zero]
            split_ifs with hi
            · rw [insertedStep_update fixed hs grid datum x k z i hi.le,
                Function.update_of_ne (by intro h; exact hij (Fin.ext (by omega)))]
            · rfl
        _ = _ := by rw [Finset.sum_add_distrib]; simp
    unfold partialTreeTranslation insertionCoordinateStep
    rw [if_neg hkzero, Function.update_of_ne (by omega : 0 ≠ k), hsum]
    ring

/-- Paper: b:sp-subs. The actual next-stage integrand is an exact integer translate in the original
current coordinate, before applying any modulus or Cauchy--Schwarz step. -/
theorem partialTreeTranslation_coordinate_shift {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (x : ℕ → ℤ) (k : ℕ) (z : ℤ)
    (hk : k ≤ (parameterTree fixed).processed.length) :
    partialTreeTranslation fixed hs grid datum (Function.update x k z) (k + 1) =
      partialTreeTranslation fixed hs grid datum
        (Function.update x k (z + insertionShift fixed hs grid datum x k)) k := by
  rw [partialTreeTranslation_succ, insertionShift_update,
    partialTreeTranslation_update fixed hs grid datum x k z hk,
    partialTreeTranslation_update fixed hs grid datum x k _ hk]
  have hstep : insertionCoordinateStep fixed hs grid datum (Function.update x k z) k =
      insertionCoordinateStep fixed hs grid datum x k := by
    by_cases hz : k = 0
    · simp [insertionCoordinateStep, hz]
    · have hcreated : (parameterTree fixed).processed.length ≤ (parameterTree fixed).created.length := by
        have h := congrArg List.length (parameterTree_queue_partition fixed)
        simp only [List.length_append, List.length_map] at h
        omega
      let i : Fin (parameterTree fixed).created.length := ⟨k - 1, by omega⟩
      have hi : i.val + 1 = k := by dsimp [i]; omega
      have hip := (treeCausalPlan fixed hs).parent_le i
      change (treeNode fixed i).parent ≤ i.val at hip
      simp only [insertionCoordinateStep, if_neg hz]
      have h := insertedStep_update fixed hs grid datum x k z i (by omega)
      rw [hi] at h
      exact_mod_cast h
  rw [hstep]
  ring

end GelfondSarnak.Local
