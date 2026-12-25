module

public import GelfondSarnak.Local.HistoryLeafShifts
public import GelfondSarnak.Local.CubeInputScales
public import GelfondSarnak.Local.UpperDrawPool

@[expose] public section

/-! # Every actual independent drawing history obeys the original leaf budgets -/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Local

open Classical Parameters Targets Probability Filter
open scoped BigOperators

/-- The actual nonaffine drawing length at leaf `e`, exactly `Q^(2 F_e)`. -/
def originalLeafDrawLength {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ) (e : ℕ) : ℕ :=
  localRadix fixed (localEpsilon fixed) N ^ (2 * leafDifferenceExponent shape.degree (leafCount fixed) e)

/-- Paper: b:sp-iteration. Every actual drawing interval is nonempty at every scale. -/
theorem originalLeafDrawLength_pos {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ) (e : ℕ) :
    0 < originalLeafDrawLength fixed N e := by
  unfold originalLeafDrawLength localRadix
  exact pow_pos (pow_pos (by have := shape.base_ge_two fixed.reference.2.1; omega) _) _

/-- Paper: b:sp-iteration. The common pool reads precisely the integer cube-pair displacement at the
selected original stage. -/
theorem upperDrawPoolVector_face_sum (stages : ℕ) (directions length : ℕ → ℕ)
    (n : ℕ) (hn : n < stages) (draw : UpperDrawPool stages directions length)
    (mask : Finset (Fin (directions n))) :
    (∑ j ∈ mask, upperDrawPoolVector stages directions length n draw j) = cubePairShiftInt mask (draw ⟨n, hn⟩) := by
  simp only [upperDrawPoolVector, dif_pos hn, cubePairShiftInt, drawDifference, drawStep]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Paper: b:sp-iteration, b:sp-lowform. The original drawing-length budget bounds every actual face
displacement, before any probabilities or support restrictions are used. -/
theorem original_draw_face_bound {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ)
    (directions : ℕ → ℕ) (e : Fin (leafCount fixed))
    (hbudget : directions e.val * originalLeafDrawLength fixed N e.val ≤ actualUpperLeafLength fixed N e.val)
    (draw : UpperDrawPool (leafCount fixed) directions (originalLeafDrawLength fixed N))
    (mask : Finset (Fin (directions e.val))) :
    |((∑ j ∈ mask, upperDrawPoolVector (leafCount fixed) directions (originalLeafDrawLength fixed N) e.val draw j : ℤ) : ℝ)| ≤
      actualUpperLeafLength fixed N e.val := by
  rw [upperDrawPoolVector_face_sum _ _ _ e.val e.isLt]
  exact cubePairShiftInt_abs_le_length mask (draw e) hbudget

/-- Paper: b:sp-iteration, b:sp-lowform. For every fixed total direction cap, all original actual
drawing histories and all original copy masks are admissible leaf displacements at one common
threshold. -/
theorem eventually_original_history_shifts_admissible {shape : LocalShape} (fixed : LocalFixed shape)
    (A : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ directions : ℕ → ℕ,
      (∀ e : Fin (leafCount fixed), directions e.val ≤ A) →
      ∀ n : ℕ, n ≤ leafCount fixed →
      ∀ h : History (UpperDrawPool (leafCount fixed) directions (originalLeafDrawLength fixed N)) n,
      ∀ copy : UpperCopyIndex directions n,
        AdmissibleLeafShift fixed N
          (upperHistoryLeafShift (parameterTree fixed).processed.length directions
            (upperDrawPoolVector (leafCount fixed) directions (originalLeafDrawLength fixed N)) n h copy) := by
  filter_upwards [eventually_actual_leaf_cube_budget fixed A] with N hbudget
  intro directions hcap n hn h copy
  apply upperHistoryLeafShift_admissible fixed N directions _ _ n hn h copy
  intro e draw mask
  apply original_draw_face_bound fixed N directions e _ draw mask
  have hnode : (parameterTree fixed).processed.length < (originalLeafNodeIndex fixed e).val + 1 := by
    dsimp [originalLeafNodeIndex]
    omega
  have hb := (hbudget (originalLeafNodeIndex fixed e) hnode (directions e.val) (hcap e)).1
  have hb' : (directions e.val + 1) * originalLeafDrawLength fixed N e.val ≤ actualUpperLeafLength fixed N e.val := by
    simpa only [originalNodeDrawLength, originalNodeInputLength, originalLeafNodeIndex,
      Nat.add_sub_cancel_left, originalLeafDrawLength, if_neg (by omega : ¬ (parameterTree fixed).processed.length + e.val + 1 ≤ (parameterTree fixed).processed.length)] using hb
  exact (Nat.mul_le_mul_right _ (Nat.le_succ (directions e.val))).trans hb' 

end GelfondSarnak.Local
