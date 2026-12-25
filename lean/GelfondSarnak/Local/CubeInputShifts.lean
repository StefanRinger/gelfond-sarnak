module

public import GelfondSarnak.Local.ShiftedInputs
public import GelfondSarnak.Local.OffsetPairs

@[expose] public section

/-! # Actual integer difference-pair cube displacements at every leaf -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Local

open Classical Parameters Targets
open scoped BigOperators

/-- The literal integer displacement of a finite difference-pair cube vertex. -/
def cubePairShiftInt {κ : Type*} [Fintype κ] {B : ℕ}
    (mask : Finset κ) (draws : κ → Fin B × Fin B) : ℤ :=
  ∑ j ∈ mask, (((draws j).1.val : ℤ) - (draws j).2.val)

/-- Paper: original offset marginals in b:local-window. The real polynomial reader uses exactly the
integer cube displacement. -/
theorem cubePairShiftInt_cast {κ : Type*} [Fintype κ] {B : ℕ}
    (mask : Finset κ) (draws : κ → Fin B × Fin B) :
    (cubePairShiftInt mask draws : ℝ) = cubePairShift mask draws := by
  simp [cubePairShiftInt, cubePairShift]

/-- Paper: b:sp-lowform. Every cube displacement is bounded by the number of active directions times
the actual drawing length. -/
theorem cubePairShiftInt_abs_le {κ : Type*} [Fintype κ] {B : ℕ}
    (mask : Finset κ) (draws : κ → Fin B × Fin B) :
    |(cubePairShiftInt mask draws : ℝ)| ≤ (mask.card : ℝ) * B := by
  rw [cubePairShiftInt_cast]
  unfold cubePairShift
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (g := fun _ => (B : ℝ)) (fun j _ => ?_)).trans
  · simp
  · have hp : (0 : ℝ) ≤ (draws j).1.val := Nat.cast_nonneg _
    have hq : (0 : ℝ) ≤ (draws j).2.val := Nat.cast_nonneg _
    have hpB : ((draws j).1.val : ℝ) ≤ B := by exact_mod_cast (draws j).1.isLt.le
    have hqB : ((draws j).2.val : ℝ) ≤ B := by exact_mod_cast (draws j).2.isLt.le
    rw [abs_le]
    constructor <;> linarith

/-- Paper: b:sp-lowform. The original direction-count budget bounds every vertex, including the
empty mask. -/
theorem cubePairShiftInt_abs_le_length {a B Y : ℕ} (mask : Finset (Fin a))
    (draws : Fin a → Fin B × Fin B) (hbudget : a * B ≤ Y) :
    |(cubePairShiftInt mask draws : ℝ)| ≤ Y := by
  apply (cubePairShiftInt_abs_le mask draws).trans
  have hcard : mask.card ≤ a := (Finset.card_le_card (Finset.subset_univ mask)).trans_eq (by simp)
  have hmul := Nat.mul_le_mul_right B hcard
  exact_mod_cast hmul.trans hbudget

/-- The concrete cube shift uses independent direction pairs at each leaf and zero on every original
internal coordinate. -/
def leafCubeShift {shape : LocalShape} (fixed : LocalFixed shape)
    (directions length : Fin (parameterTree fixed).created.length → ℕ)
    (masks : (i : Fin (parameterTree fixed).created.length) → Finset (Fin (directions i)))
    (draws : (i : Fin (parameterTree fixed).created.length) →
      Fin (directions i) → Fin (length i) × Fin (length i)) (j : ℕ) : ℤ :=
  if h : (parameterTree fixed).processed.length < j ∧ j ≤ (parameterTree fixed).created.length then
    cubePairShiftInt (masks ⟨j - 1, by omega⟩) (draws ⟨j - 1, by omega⟩)
  else 0

/-- Paper: b:sp-lowform. The explicit cube reader vanishes at every root or internal coordinate. -/
theorem leafCubeShift_internal {shape : LocalShape} (fixed : LocalFixed shape)
    (directions length : Fin (parameterTree fixed).created.length → ℕ)
    (masks : (i : Fin (parameterTree fixed).created.length) → Finset (Fin (directions i)))
    (draws : (i : Fin (parameterTree fixed).created.length) →
      Fin (directions i) → Fin (length i) × Fin (length i))
    (j : ℕ) (hj : j ≤ (parameterTree fixed).processed.length) :
    leafCubeShift fixed directions length masks draws j = 0 := by
  rw [leafCubeShift, dif_neg (by omega)]

/-- Paper: b:sp-lowform. The explicit reader returns the exact selected difference-pair displacement
at each actual leaf. -/
theorem leafCubeShift_leaf {shape : LocalShape} (fixed : LocalFixed shape)
    (directions length : Fin (parameterTree fixed).created.length → ℕ)
    (masks : (i : Fin (parameterTree fixed).created.length) → Finset (Fin (directions i)))
    (draws : (i : Fin (parameterTree fixed).created.length) →
      Fin (directions i) → Fin (length i) × Fin (length i))
    (i : Fin (parameterTree fixed).created.length)
    (hi : (parameterTree fixed).processed.length < i.val + 1) :
    leafCubeShift fixed directions length masks draws (i.val + 1) = cubePairShiftInt (masks i) (draws i) := by
  rw [leafCubeShift, dif_pos (show (parameterTree fixed).processed.length < i.val + 1 ∧
    i.val + 1 ≤ (parameterTree fixed).created.length by omega)]
  rfl

/-- Paper: b:sp-lowform. Actual cube directions satisfying `a_e B_e ≤ Y_e` produce admissible
original leaf shifts, simultaneously for every mask and every draw. -/
theorem leafCubeShift_admissible {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ)
    (directions length : Fin (parameterTree fixed).created.length → ℕ)
    (masks : (i : Fin (parameterTree fixed).created.length) → Finset (Fin (directions i)))
    (draws : (i : Fin (parameterTree fixed).created.length) →
      Fin (directions i) → Fin (length i) × Fin (length i))
    (hbudget : ∀ i, (parameterTree fixed).processed.length < i.val + 1 →
      directions i * length i ≤ originalNodeInputLength fixed N i) :
    AdmissibleLeafShift fixed N (leafCubeShift fixed directions length masks draws) := by
  refine ⟨leafCubeShift_internal fixed directions length masks draws, ?_⟩
  intro i hi
  rw [leafCubeShift_leaf fixed directions length masks draws i hi]
  exact cubePairShiftInt_abs_le_length (masks i) (draws i) (hbudget i hi)

end GelfondSarnak.Local
