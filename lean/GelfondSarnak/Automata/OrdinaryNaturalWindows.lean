import GelfondSarnak.Automata.SelectedRealWindows

/-!
# Ordinary real-window expansions for every comparison output row

The original, structured and normalized balanced outputs all use the same ordinary transition tables
when no centered window is selected. The actual natural values expand on the original real cells
over actual full-image histories. Only the final finite coefficient changes with the choice of
output row.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

/-- The three terminal rows occurring in the actual comparison. -/
inductive ComparisonRowKind where
  | original
  | structured
  | balanced
  deriving DecidableEq

namespace ResetFrame

variable {q : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
  {M : Automaton q S} (F : ResetFrame M)

/-- The original comparison row selected without modifying transitions. -/
def comparisonOutputRow (hq : 2 ≤ q) (zero : Fin q) (output : S → A)
    (test : A → ℂ) (kind : ComparisonRowKind) : Automaton.ImageState (S := S) → ℂ :=
  match kind with
  | .original => comparisonOriginalRow output test
  | .structured => F.comparisonStructuredRow hq zero output test
  | .balanced => F.comparisonBalancedRow hq zero output test

/-- Paper: b:aut-comparison. All three actual terminal rows
are unit bounded on the unchanged tracked transition machine. -/
theorem norm_comparisonOutputRow_le_one (hq : 2 ≤ q) (zero : Fin q)
    (output : S → A) (test : A → ℂ) (htest : ∀ a, ‖test a‖ ≤ 1)
    (kind : ComparisonRowKind) (state : Automaton.ImageState (S := S)) :
    ‖F.comparisonOutputRow hq zero output test kind state‖ ≤ 1 := by
  cases kind with
  | original => exact norm_comparisonOriginalRow_le_one output test htest state
  | structured => exact F.norm_comparisonStructuredRow_le_one hq zero output test htest state
  | balanced => exact F.norm_comparisonBalancedRow_le_one hq zero output test htest state

/-- Paper: b:aut-comparison. Each unchanged comparison row
on the original natural input is its literal original value, structured
expectation, or normalized difference, respectively. -/
theorem comparisonOutputRow_lsdOutput (hq : 2 ≤ q) (zero : Fin q)
    (output : S → A) (test : A → ℂ) (kind : ComparisonRowKind) (n : ℕ) :
    M.tracked.lsdOutput hq (F.comparisonOutputRow hq zero output test kind) n =
      match kind with
      | .original => test (M.lsdOutput hq output n)
      | .structured => (F.paddedWordLaw hq zero output (lsdDigits hq n)).expectation test
      | .balanced => (test (M.lsdOutput hq output n) -
          (F.paddedWordLaw hq zero output (lsdDigits hq n)).expectation test) / 2 := by
  cases kind with
  | original => exact comparisonOriginalRow_lsdOutput M hq output test n
  | structured => exact F.comparisonStructuredRow_lsdOutput hq zero output test n
  | balanced => exact F.comparisonBalancedRow_lsdOutput hq zero output test n

/-- Paper: b:aut-comparison. Every ordinary terminal row in
the comparison can be evaluated on the same sufficiently long fixed
window word as on its canonical natural-number input. -/
theorem comparisonOutputRow_fixedLSDWord (hq : 2 ≤ q) (output : S → A)
    (test : A → ℂ) (hzero : ∀ s, output (M.step ⟨0, by omega⟩ s) = output s)
    (kind : ComparisonRowKind) (length n : ℕ) (hn : n < q ^ length) :
    F.comparisonOutputRow hq ⟨0, by omega⟩ output test kind
        (M.tracked.run (fixedLSDWord (q := q) (by omega) length n) M.tracked.initial) =
      M.tracked.lsdOutput hq (F.comparisonOutputRow hq ⟨0, by omega⟩ output test kind) n := by
  cases kind with
  | original =>
    change comparisonOriginalRow output test
      (M.tracked.run (fixedLSDWord (q := q) (by omega) length n) M.tracked.initial) = _
    rw [F.comparisonOutputRow_lsdOutput]
    change test (output (M.tracked.run _ _).val.2) = _
    rw [M.tracked_run]
    exact congrArg test (M.output_fixedLSDWord_eq_lsdOutput hq output hzero length n hn)
  | structured => exact F.comparisonStructuredRow_fixedLSDWord hq output test hzero length n hn
  | balanced => exact F.comparisonBalancedRow_fixedLSDWord hq output test hzero length n hn

/-- The original ordinary terminal coefficient on the finite history array. -/
def ordinaryComparisonBoundaryCoefficient (hq : 2 ≤ q) (zero : Fin q)
    (output : S → A) (test : A → ℂ) (kind : ComparisonRowKind) {r : ℕ}
    (index : M.ReachableBoundaryAssignments r) : ℂ :=
  F.comparisonOutputRow hq zero output test kind
    (Automaton.ordinaryBoundaryExit M.tracked.initial index.val)

/-- Paper: b:aut-comparison. Each actual ordinary coefficient
is unit bounded and depends only on the fixed finite history indices. -/
theorem norm_ordinaryComparisonBoundaryCoefficient_le_one (hq : 2 ≤ q)
    (zero : Fin q) (output : S → A) (test : A → ℂ) (htest : ∀ a, ‖test a‖ ≤ 1)
    (kind : ComparisonRowKind) {r : ℕ} (index : M.ReachableBoundaryAssignments r) :
    ‖F.ordinaryComparisonBoundaryCoefficient hq zero output test kind index‖ ≤ 1 :=
  F.norm_comparisonOutputRow_le_one hq zero output test htest kind _

/-- Paper: b:aut-comparison. Every ordinary history expansion
has the original scale-independent finite coefficient budget. -/
theorem sum_norm_ordinaryComparisonBoundaryCoefficient_le (hq : 2 ≤ q)
    (zero : Fin q) (output : S → A) (test : A → ℂ) (htest : ∀ a, ‖test a‖ ≤ 1)
    (kind : ComparisonRowKind) (r : ℕ) :
    (∑ index : M.ReachableBoundaryAssignments r,
      ‖F.ordinaryComparisonBoundaryCoefficient hq zero output test kind index‖) ≤
      (Fintype.card (Automaton.ImageState (S := S)) : ℝ) ^ r := by
  calc
    _ ≤ ∑ _index : M.ReachableBoundaryAssignments r, (1 : ℝ) :=
      Finset.sum_le_sum fun index _ =>
        F.norm_ordinaryComparisonBoundaryCoefficient_le_one hq zero output test htest kind index
    _ = (Fintype.card (M.ReachableBoundaryAssignments r) : ℝ) := by simp
    _ ≤ _ := by exact_mod_cast M.card_reachableBoundaryAssignments_le r

/-- Paper: b:aut-comparison, window:substitution. Each actual
natural comparison output has an exact ordinary expansion on the original
real-window cells. This includes the normalized balanced output in the
first Type-II group; its transitions remain the same zero-or-one entries. -/
theorem comparisonNaturalOutput_eq_ordinary_realWindows (hq : 2 ≤ q)
    (output : S → A) (test : A → ℂ)
    (hzero : ∀ s, output (M.step ⟨0, by omega⟩ s) = output s)
    (kind : ComparisonRowKind) (b r : ℕ) (y : ℝ) (hy : 0 ≤ ⌊y⌋)
    (hrange : ⌊y⌋.toNat < q ^ (b * r)) :
    M.tracked.lsdOutput hq (F.comparisonOutputRow hq ⟨0, by omega⟩ output test kind) ⌊y⌋.toNat =
      ∑ index : M.ReachableBoundaryAssignments r,
        M.ordinaryBoundaryWeight M.tracked.initial
          (fun h : Fin r => comparisonRealWindowWord hq b y h.val) index.val *
          F.ordinaryComparisonBoundaryCoefficient hq ⟨0, by omega⟩ output test kind index := by
  have hin : M.HasImageHistory M.tracked.initial :=
    ⟨[], M.image_nil Finset.univ⟩
  rw [← F.comparisonOutputRow_fixedLSDWord hq output test hzero kind _ _ hrange]
  exact (M.sum_reachableBoundaryWeight_realWindows hq M.tracked.initial hin b r y hy
    (F.comparisonOutputRow hq ⟨0, by omega⟩ output test kind)).symm

end ResetFrame
end
end GelfondSarnak.Automata
