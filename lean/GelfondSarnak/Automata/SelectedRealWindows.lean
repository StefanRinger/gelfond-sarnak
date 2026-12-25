import GelfondSarnak.Automata.FixedNaturalOutputs
import GelfondSarnak.Automata.ComparisonWordPartition
import GelfondSarnak.Automata.ReachableSelectedExpansion

/-!
# The selected centered expansion on the original real windows

The original real readout supplies the literal words in every transition
entry. Splitting at the selected original height preserves all lower and
higher heights. The natural balanced output then has the same exact
history-restricted expansion, with coefficients independent of the scale,
the real input and every inner word value.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

/-- The original real window word at zero-based height `height`. -/
def comparisonRealWindowWord {q : ℕ} (hq : 2 ≤ q) (b : ℕ)
    (y : ℝ) (height : ℕ) : List (Fin q) :=
  fixedLSDWord (q := q) (by omega) b
    (windowReadout (q ^ b) (y / (q ^ b : ℕ) ^ (height + 1)))

/-- Paper: b:aut-comparison. The original real-window word
splits at the selected actual height, without replacing or duplicating
any lower, selected or higher window. -/
theorem fixedLSDWord_eq_selectedRealWindows {q : ℕ} (hq : 2 ≤ q)
    (b lowerCount higherCount : ℕ) (y : ℝ) (hy : 0 ≤ ⌊y⌋) :
    fixedLSDWord (q := q) (by omega) (b * (lowerCount + (higherCount + 1))) ⌊y⌋.toNat =
      (List.ofFn (fun h : Fin lowerCount => comparisonRealWindowWord hq b y h.val)).flatten ++
        (comparisonRealWindowWord hq b y lowerCount ++
          (List.ofFn (fun h : Fin higherCount =>
            comparisonRealWindowWord hq b y (lowerCount + 1 + h.val))).flatten) := by
  rw [fixedLSDWord_eq_realWindowWords hq b _ y hy]
  change (List.ofFn (fun h : Fin (lowerCount + (higherCount + 1)) =>
    comparisonRealWindowWord hq b y h.val)).flatten = _
  rw [List.ofFn_add, List.flatten_append, List.ofFn_succ, List.flatten_cons]
  simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_zero, Fin.val_succ,
    Nat.add_zero]
  congr 3
  apply congrArg List.ofFn
  funext h
  congr 1
  omega

namespace ResetFrame

variable {q : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
  {M : Automaton q S} (F : ResetFrame M)

/-- Paper: b:aut-comparison, window:substitution. The actual
balanced fixed-word row has an exact expansion over the original real
window cells and actual full-image histories at every boundary. -/
theorem comparisonBalancedRow_eq_selected_realWindows (hq : 2 ≤ q)
    (zero : Fin q) (output : S → A) (test : A → ℂ)
    (hzero : ∀ s, output (M.step zero s) = output s)
    (incoming : Automaton.ImageState (S := S)) (hin : M.HasImageHistory incoming)
    (b lowerCount higherCount : ℕ) (y : ℝ) (hy : 0 ≤ ⌊y⌋) :
    F.comparisonBalancedRow hq zero output test
        (M.tracked.run (fixedLSDWord (q := q) (by omega)
          (b * (lowerCount + (higherCount + 1))) ⌊y⌋.toNat) incoming) =
      ∑ index : M.ReachableSelectedBoundaryAssignments lowerCount higherCount,
        F.selectedBoundaryWeight hq incoming
          (fun h : Fin lowerCount => comparisonRealWindowWord hq b y h.val)
          (comparisonRealWindowWord hq b y lowerCount)
          (fun h : Fin higherCount =>
            comparisonRealWindowWord hq b y (lowerCount + 1 + h.val)) index.val *
          F.selectedBoundaryCoefficient hq zero output test index.val := by
  rw [fixedLSDWord_eq_selectedRealWindows hq b lowerCount higherCount y hy]
  exact F.comparisonBalancedRow_eq_reachable_selected_expansion hq zero output test hzero
    incoming hin _ _ _

/-- Paper: b:aut-comparison, window:substitution. The actual
natural balanced output equals the selected original-cell expansion
whenever the fixed window range contains the true nonnegative floor.
All boundary indices have actual image histories, and all terminal
coefficients are independent of the real input and the window scale. -/
theorem comparisonNaturalBalanced_eq_selected_realWindows (hq : 2 ≤ q)
    (output : S → A) (test : A → ℂ)
    (hzero : ∀ s, output (M.step ⟨0, by omega⟩ s) = output s)
    (b lowerCount higherCount : ℕ) (y : ℝ) (hy : 0 ≤ ⌊y⌋)
    (hrange : ⌊y⌋.toNat < q ^ (b * (lowerCount + (higherCount + 1)))) :
    M.tracked.lsdOutput hq (F.comparisonBalancedRow hq ⟨0, by omega⟩ output test) ⌊y⌋.toNat =
      ∑ index : M.ReachableSelectedBoundaryAssignments lowerCount higherCount,
        F.selectedBoundaryWeight hq M.tracked.initial
          (fun h : Fin lowerCount => comparisonRealWindowWord hq b y h.val)
          (comparisonRealWindowWord hq b y lowerCount)
          (fun h : Fin higherCount =>
            comparisonRealWindowWord hq b y (lowerCount + 1 + h.val)) index.val *
          F.selectedBoundaryCoefficient hq ⟨0, by omega⟩ output test index.val := by
  have hin : M.HasImageHistory M.tracked.initial :=
    ⟨[], M.image_nil Finset.univ⟩
  rw [← F.comparisonBalancedRow_fixedLSDWord hq output test hzero _ _ hrange]
  exact F.comparisonBalancedRow_eq_selected_realWindows hq ⟨0, by omega⟩ output test hzero
    M.tracked.initial hin b lowerCount higherCount y hy

/-- Paper: b:aut-comparison. The same exact original-window
expansion applies to half of the literal automatic value minus the
literal original structured one-letter expectation. -/
theorem naturalDifference_eq_selected_realWindows (hq : 2 ≤ q)
    (output : S → A) (test : A → ℂ)
    (hzero : ∀ s, output (M.step ⟨0, by omega⟩ s) = output s)
    (b lowerCount higherCount : ℕ) (y : ℝ) (hy : 0 ≤ ⌊y⌋)
    (hrange : ⌊y⌋.toNat < q ^ (b * (lowerCount + (higherCount + 1)))) :
    (test (M.lsdOutput hq output ⌊y⌋.toNat) -
      (F.paddedWordLaw hq ⟨0, by omega⟩ output (lsdDigits hq ⌊y⌋.toNat)).expectation test) / 2 =
      ∑ index : M.ReachableSelectedBoundaryAssignments lowerCount higherCount,
        F.selectedBoundaryWeight hq M.tracked.initial
          (fun h : Fin lowerCount => comparisonRealWindowWord hq b y h.val)
          (comparisonRealWindowWord hq b y lowerCount)
          (fun h : Fin higherCount =>
            comparisonRealWindowWord hq b y (lowerCount + 1 + h.val)) index.val *
          F.selectedBoundaryCoefficient hq ⟨0, by omega⟩ output test index.val := by
  rw [← F.comparisonBalancedRow_lsdOutput]
  exact F.comparisonNaturalBalanced_eq_selected_realWindows hq output test hzero
    b lowerCount higherCount y hy hrange

end ResetFrame
end
end GelfondSarnak.Automata
