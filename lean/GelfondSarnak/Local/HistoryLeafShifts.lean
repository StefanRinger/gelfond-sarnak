module

public import GelfondSarnak.Local.PopulationLowerData
public import GelfondSarnak.Local.CubePointArithmetic
public import GelfondSarnak.Local.UpperHistory

@[expose] public section

/-! # Exact coordinate leaf shifts represented by every original upper history -/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Local

open Classical Parameters Targets Probability
open scoped BigOperators

/-- At stage `n`, only the actual leaf coordinate `P+n+1` receives its literal face sum. -/
def upperHistoryLeafShift {δ : Type*} (P : ℕ) (directions : ℕ → ℕ)
    (read : (n : ℕ) → δ → Fin (directions n) → ℤ) :
    (n : ℕ) → History δ n → UpperCopyIndex directions n → ℕ → ℤ
  | 0, _, _ => fun _ => 0
  | n + 1, h, copy => Function.update (upperHistoryLeafShift P directions read n h.1 copy.1)
      (P + n + 1) (∑ j ∈ copy.2, read n h.2 j)

/-- Paper: b:sp-iteration. A preceding upper history never changes a root, an internal coordinate,
the current leaf or any future leaf. -/
theorem upperHistoryLeafShift_zero_outside {δ : Type*} (P : ℕ) (directions : ℕ → ℕ)
    (read : (n : ℕ) → δ → Fin (directions n) → ℤ) (n : ℕ) (h : History δ n)
    (copy : UpperCopyIndex directions n) (j : ℕ) (hj : j ≤ P ∨ P + n < j) :
    upperHistoryLeafShift P directions read n h copy j = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [upperHistoryLeafShift, Function.update_of_ne (show j ≠ P + n + 1 by omega)]
    exact ih h.1 copy.1 (by omega)

/-- Paper: b:sp-iteration. Every zero-face history produces the identically zero coordinate
displacement. -/
theorem upperHistoryLeafShift_zero_copy {δ : Type*} (P : ℕ) (directions : ℕ → ℕ)
    (read : (n : ℕ) → δ → Fin (directions n) → ℤ) (n : ℕ) (h : History δ n) :
    upperHistoryLeafShift P directions read n h (zeroUpperCopyIndex directions n) = fun _ => 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Function.update (upperHistoryLeafShift P directions read n h.1 (zeroUpperCopyIndex directions n))
      (P + n + 1) 0 = fun _ => 0
    rw [ih]
    funext j
    by_cases hj : j = P + n + 1 <;> simp [hj]

/-- Paper: b:sp-iteration. The same zero-face history retains zero offset and zero conjugation count
in the actual copy recursion. -/
theorem upperHistoryCopies_zero {δ : Type*} (directions : ℕ → ℕ) (D : ℕ → ℤ)
    (read : (n : ℕ) → δ → Fin (directions n) → ℤ) (n : ℕ) (h : History δ n) :
    upperHistoryCopies directions D read n h (zeroUpperCopyIndex directions n) = ⟨0, 0⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [upperHistoryCopies, zeroUpperCopyIndex, expandedUpperCopies, ih,
      Finset.sum_empty, mul_zero, add_zero, Finset.card_empty]

/-- Paper: b:sp-iteration, b:sp-lowform. The entire actual chronological copy displacement is
exactly the original tree translation at its corresponding coordinate leaf shift. -/
theorem upperHistoryLeafShift_point {δ : Type*} {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (x : ℕ → ℤ) (directions : ℕ → ℕ) (D : ℕ → ℤ)
    (read : (n : ℕ) → δ → Fin (directions n) → ℤ)
    (hD : ∀ e : Fin (leafCount fixed), D e.val =
      (actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length
        ((originalLeafNodeIndex fixed e).val + 1) : ℤ))
    (n : ℕ) (hn : n ≤ leafCount fixed) (h : History δ n) (copy : UpperCopyIndex directions n) :
    shiftedTreePoint fixed hs grid datum x
      (upperHistoryLeafShift (parameterTree fixed).processed.length directions read n h copy) =
      actualTreeTranslation fixed hs grid datum x + (upperHistoryCopies directions D read n h copy).offset := by
  induction n with
  | zero => simp only [upperHistoryLeafShift, shiftedTreePoint_zero, upperHistoryCopies, add_zero]
  | succ n ih =>
    let e : Fin (leafCount fixed) := ⟨n, by omega⟩
    have hcurrent : upperHistoryLeafShift (parameterTree fixed).processed.length directions read n h.1 copy.1
        ((originalLeafNodeIndex fixed e).val + 1) = 0 :=
      upperHistoryLeafShift_zero_outside _ directions read n h.1 copy.1 _ (Or.inr (by dsimp [e, originalLeafNodeIndex]; omega))
    change shiftedTreePoint fixed hs grid datum x
      (Function.update (upperHistoryLeafShift (parameterTree fixed).processed.length directions read n h.1 copy.1)
        ((originalLeafNodeIndex fixed e).val + 1) (∑ j ∈ copy.2, read n h.2 j)) = _
    rw [shiftedTreePoint_update_shift, hcurrent, sub_zero, ih (by omega) h.1 copy.1]
    rw [← hD e]
    simp only [upperHistoryCopies, expandedUpperCopies]
    dsimp only [e]
    ring

/-- Paper: b:sp-iteration, b:sp-lowform. Every actual upper-history family satisfies the exact
copied-offset interface used by the original lower population. -/
theorem upperHistoryLeafShift_offsets {δ : Type*} {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (v : OriginalTreeSample fixed N) (directions : ℕ → ℕ) (D : ℕ → ℤ)
    (read : (n : ℕ) → δ → Fin (directions n) → ℤ)
    (hD : ∀ e : Fin (leafCount fixed), D e.val =
      (actualTreeSteps fixed hs grid datum (originalSampleInput fixed N v) (parameterTree fixed).created.length
        ((originalLeafNodeIndex fixed e).val + 1) : ℤ))
    (n : ℕ) (hn : n ≤ leafCount fixed) (h : History δ n) :
    OriginalCopyLeafOffsets fixed hs grid datum v (upperHistoryCopies directions D read n h)
      (upperHistoryLeafShift (parameterTree fixed).processed.length directions read n h) := by
  intro copy
  have hh := upperHistoryLeafShift_point fixed hs grid datum (originalSampleInput fixed N v)
    directions D read hD n hn h copy
  unfold shiftedTreePoint at hh
  exact (add_left_cancel hh).symm

/-- Paper: b:sp-iteration, b:sp-lowform. Separate bounds on each actual face sum imply admissibility
of every complete chronological copy; no displacements from different leaves are combined in one
coordinate. -/
theorem upperHistoryLeafShift_admissible {δ : Type*} {shape : LocalShape} (fixed : LocalFixed shape)
    (N : ℝ) (directions : ℕ → ℕ) (read : (n : ℕ) → δ → Fin (directions n) → ℤ)
    (hread : ∀ (e : Fin (leafCount fixed)) (draw : δ) (mask : Finset (Fin (directions e.val))),
      |((∑ j ∈ mask, read e.val draw j : ℤ) : ℝ)| ≤ actualUpperLeafLength fixed N e.val)
    (n : ℕ) (hn : n ≤ leafCount fixed) (h : History δ n) (copy : UpperCopyIndex directions n) :
    AdmissibleLeafShift fixed N
      (upperHistoryLeafShift (parameterTree fixed).processed.length directions read n h copy) := by
  induction n with
  | zero => exact admissibleLeafShift_zero fixed N
  | succ n ih =>
    have hprevious := ih (by omega) h.1 copy.1
    constructor
    · intro j hj
      exact upperHistoryLeafShift_zero_outside _ directions read (n + 1) h copy j (Or.inl hj)
    · intro i hi
      change |((Function.update
        (upperHistoryLeafShift (parameterTree fixed).processed.length directions read n h.1 copy.1)
        ((parameterTree fixed).processed.length + n + 1) (∑ j ∈ copy.2, read n h.2 j)
        (i.val + 1) : ℤ) : ℝ)| ≤ _
      by_cases heq : i.val + 1 = (parameterTree fixed).processed.length + n + 1
      · rw [heq, Function.update_self]
        let e : Fin (leafCount fixed) := ⟨n, by omega⟩
        have hlength : originalNodeInputLength fixed N i = actualUpperLeafLength fixed N n := by
          rw [originalNodeInputLength, if_neg (by omega)]
          congr 1
          omega
        rw [hlength]
        exact hread e h.2 copy.2
      · rw [Function.update_of_ne heq]
        exact hprevious.2 i hi

end GelfondSarnak.Local
