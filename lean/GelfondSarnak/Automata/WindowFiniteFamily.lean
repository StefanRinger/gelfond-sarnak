import GelfondSarnak.Automata.WindowBackwardMoments

/-!
# The actual finite machine family and its original offset moments

The foreign index set is the complement of the distinguished machine in
the original `Fin s` family. Its cardinality plus one is exactly `s`.
The actual bad sets and backward operators are connected to the original
single-offset majorant by this exact reindexing.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical

/-- Paper: b:finite-window. The foreign-machine count plus the
distinguished machine is the original total count. -/
theorem card_foreignOffsets_add_one {s : ℕ} (j₀ : Fin s)
    [Fintype {j : Fin s // j ≠ j₀}] :
    Fintype.card {j : Fin s // j ≠ j₀} + 1 = s := by
  have hcard : Fintype.card {j : Fin s // j ≠ j₀} = s - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
  have hs := j₀.isLt
  omega

variable {q s : ℕ} {S : Fin s → Type*}
  [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
  {M : ∀ j, Automaton q (S j)} (frames : ∀ j, ResetFrame (M j))

/-- The actual scale data with the original distinguished machine and
exactly the original foreign machines. -/
abbrev FiniteWindowScales (hq : 2 ≤ q) (j₀ : Fin s) (a : ℕ)
    [Fintype {j : Fin s // j ≠ j₀}] :=
  (frames j₀).WindowScaleParameters
    (fun j : {j : Fin s // j ≠ j₀} => frames j.val) hq a

namespace FiniteWindowScales

variable {frames} {hq : 2 ≤ q} {j₀ : Fin s} {a : ℕ}
  [Fintype {j : Fin s // j ≠ j₀}]
  (scales : FiniteWindowScales frames hq j₀ a)

/-- The original foreign exceptional sets, extended by the empty set at
the distinguished zero offset. -/
def badSet (j : Fin s) : Finset (Fin (q ^ scales.blockLength)) :=
  if hj : j = j₀ then ∅ else ResetFrame.WindowScaleParameters.badSet scales ⟨j, hj⟩

/-- Paper: b:finite-window. Every original foreign bad set has
failure fraction at most `1/(8s)`, with the original machine count. -/
theorem badSet_fraction (j : Fin s) (hj : j ≠ j₀) :
    ((badSet scales j).card : ℝ) / (q ^ scales.blockLength : ℕ) ≤
      1 / (8 * (s : ℝ)) := by
  simpa only [badSet, dif_neg hj, card_foreignOffsets_add_one] using
    ResetFrame.WindowScaleParameters.badSet_fraction scales ⟨j, hj⟩

/-- Paper: b:finite-window. The actual foreign good predicate is
exactly the original finite-family predicate used by the moments. -/
theorem good_iff (D : Fin s → Fin (q ^ scales.blockLength)) :
    (∀ o : {j : Fin s // j ≠ j₀}, D o.val ∉ ResetFrame.WindowScaleParameters.badSet scales o) ↔
      automataGoodBlock j₀ (badSet scales) D := by
  constructor
  · intro h j hj
    simpa only [badSet, dif_neg hj] using h ⟨j, hj⟩
  · intro h o
    have h' := h o.val o.property
    simpa only [badSet, dif_neg o.property] using h'

/-- Paper: b:finite-window. Restricting each original block to
the actual foreign index set leaves the true good-block count unchanged. -/
theorem good_count_eq {m : ℕ}
    (D : Fin m → Fin s → Fin (q ^ scales.blockLength)) :
    backwardGoodBlockCount
      (fun offset => ∀ o : {j : Fin s // j ≠ j₀}, offset o ∉ ResetFrame.WindowScaleParameters.badSet scales o)
      (List.ofFn (fun h o => D h o.val)) =
      backwardGoodBlockCount (automataGoodBlock j₀ (badSet scales)) (List.ofFn D) := by
  unfold backwardGoodBlockCount
  rw [length_filter_ofFn_eq_sum, length_filter_ofFn_eq_sum]
  apply Finset.sum_congr rfl
  intro h _
  rw [scales.good_iff (D h)]

/-- Paper: b:finite-window. The actual heterogeneous backward
iteration is bounded by the original finite-family moment majorant,
uniformly in every row and incoming image/carry configuration. The
positive gap and its cap are constructed from the actual common block. -/
theorem exists_uniform_backward_moment_bound (ha : 1 ≤ a) :
    ∃ g : ℝ, 0 < g ∧ (s : ℝ) * g ≤ 1 ∧ g ≤ 1 ∧
      scales.ActualBackwardMomentBound j₀ (badSet scales) Subtype.val g := by
  exact scales.exists_actualBackwardMomentBound ha j₀ (badSet scales) Subtype.val
    (card_foreignOffsets_add_one j₀) (scales.good_iff)

end FiniteWindowScales
end
end GelfondSarnak.Automata
