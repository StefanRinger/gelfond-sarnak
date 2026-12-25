module

public import GelfondSarnak.Transfer.OriginalIntervalMass
public import GelfondSarnak.Transfer.OriginalExceptions

@[expose] public section

/-! # The translated original interval is controlled by the local theorem -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Targets PolynomialRows

/-- Paper: b:sp-trans, b:sp-inner. The normalized original
interval after deleting its original bad indices is bounded by the
literal local contraction of the same original pairs. No marginal or
weight is normalized on the successful event. -/
theorem original_interval_mean_le_local_contraction {shape : LocalShape}
    (fixed : LocalFixed shape) (epsilon N : ℝ) (weights : LocalWeights shape)
    {L U : ℕ} [Nonempty (Fin U)] {ι : Type*} [Fintype ι] (inner : FiniteLaw ι)
    {Y : ℝ} (hY : 0 < Y) (A : ℤ) (bad : Finset ℕ)
    (weight : ℤ → Fin U → ℝ) (hweight : ∀ n u, 0 ≤ weight n u)
    (G : ℤ → ℂ) (shift : Fin U → ι → ℤ)
    (datum : Fin L → Fin U → LocalDatum shape)
    (hinner : ∀ n : Fin L, ∀ u,
      inner.complex (fun x => G (A + n.val + shift u x)) =
        localInnerMean fixed epsilon N weights (datum n u)) :
    ‖(Y : ℂ)⁻¹ * ∑ n ∈ Finset.range L, if n ∈ bad then 0 else
      ((FiniteLaw.uniform (Fin U)).prod inner).complex
        (fun p => (weight (A + n) p.1 : ℂ) * G (A + n + shift p.1 p.2))‖ ≤
      localContractionQuantity fixed epsilon N weights
        (originalPairData (originalIntervalMass Y bad) (originalIntervalMass_nonneg hY.le bad)
          (fun n : Fin L => weight (A + n.val)) (fun n => hweight (A + n.val)) datum)
        (fun _ => 1) := by
  have h := original_weighted_mean_le_local_contraction fixed epsilon N weights inner
    (originalIntervalMass Y bad) (originalIntervalMass_nonneg hY.le bad)
    (fun n : Fin L => weight (A + n.val)) (fun n => hweight (A + n.val)) datum
    (fun _ _ => 1) (fun (n : Fin L) u x => G (A + n.val + shift u x)) hinner
  simp only [one_mul] at h
  rw [originalIntervalMass_complex_sum Y bad
    (fun n => ((FiniteLaw.uniform (Fin U)).prod inner).complex
      (fun p => (weight (A + n) p.1 : ℂ) * G (A + n + shift p.1 p.2)))] at h
  exact h

/-- Paper: b:sp-trans, b:sp-inner. The actual translation
error and original bad-center count combine with the local contraction
without an extra conditioning or floor error. The three terms are
explicit: local contraction, N^-1, and the original N^(-9G) deletion. -/
theorem original_interval_bound_from_translation {shape : LocalShape}
    (fixed : LocalFixed shape) (epsilon N : ℝ) (weights : LocalWeights shape)
    {L U : ℕ} [Nonempty (Fin U)] {ι : Type*} [Fintype ι] (inner : FiniteLaw ι)
    {Y : ℝ} (hY : 0 < Y) (hN : 0 < N) (A : ℤ) (bad : Finset ℕ)
    (weight : ℤ → Fin U → ℝ) (hweight : ∀ n u, 0 ≤ weight n u)
    (G : ℤ → ℂ) (hG : ∀ n, ‖G n‖ ≤ 1) (shift : Fin U → ι → ℤ)
    (datum : Fin L → Fin U → LocalDatum shape)
    (hinner : ∀ n : Fin L, ∀ u,
      inner.complex (fun x => G (A + n.val + shift u x)) =
        localInnerMean fixed epsilon N weights (datum n u))
    (height : ℕ) {badConstant mainBound : ℝ}
    (hheight : ∀ n u, weight n u ≤ N ^ (height : ℝ))
    (hbad : ((Finset.range L ∩ bad).card : ℝ) ≤ badConstant * Y * N ^ (-(10 * (height : ℝ))))
    (htranslation : ‖(Y : ℂ)⁻¹ * intervalSum A L G -
      (Y : ℂ)⁻¹ * intervalSum A L
        (fun n => ((FiniteLaw.uniform (Fin U)).prod inner).complex
          (fun p => (weight n p.1 : ℂ) * G (n + shift p.1 p.2)))‖ ≤ N ^ (-1 : ℝ))
    (hlocal : localContractionQuantity fixed epsilon N weights
      (originalPairData (originalIntervalMass Y bad) (originalIntervalMass_nonneg hY.le bad)
        (fun n : Fin L => weight (A + n.val)) (fun n => hweight (A + n.val)) datum)
      (fun _ => 1) ≤ mainBound) :
    ‖(Y : ℂ)⁻¹ * intervalSum A L G‖ ≤ mainBound + N ^ (-1 : ℝ) +
      badConstant * N ^ (-(9 * (height : ℝ))) := by
  let joint := (FiniteLaw.uniform (Fin U)).prod inner
  let translated := (Y : ℂ)⁻¹ * intervalSum A L
    (fun n => joint.complex (fun p => (weight n p.1 : ℂ) * G (n + shift p.1 p.2)))
  let retained := (Y : ℂ)⁻¹ * ∑ n ∈ Finset.range L, if n ∈ bad then 0 else
    joint.complex (fun p => (weight (A + n) p.1 : ℂ) * G (A + n + shift p.1 p.2))
  have hdelete : ‖translated - retained‖ ≤ badConstant * N ^ (-(9 * (height : ℝ))) :=
    normalized_original_exception_deletion joint A L (fun n p => weight n p.1)
      (fun n p => G (n + shift p.1 p.2)) bad hY hN height
      (fun n p => hweight n p.1) (fun n p => hheight n p.1) (fun n p => hG _) hbad
  have hretained : ‖retained‖ ≤ mainBound :=
    (original_interval_mean_le_local_contraction fixed epsilon N weights inner hY A bad
      weight hweight G shift datum hinner).trans hlocal
  calc
    _ = ‖((Y : ℂ)⁻¹ * intervalSum A L G - translated) + (translated - retained) + retained‖ := by
      congr 1
      ring
    _ ≤ ‖(Y : ℂ)⁻¹ * intervalSum A L G - translated‖ + ‖translated - retained‖ + ‖retained‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ N ^ (-1 : ℝ) + badConstant * N ^ (-(9 * (height : ℝ))) + mainBound :=
      add_le_add (add_le_add htranslation hdelete) hretained
    _ = _ := by ring

end GelfondSarnak.Transfer
