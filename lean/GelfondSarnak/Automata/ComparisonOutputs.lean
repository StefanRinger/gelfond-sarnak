import GelfondSarnak.Automata.LSDOutput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The three actual output rows in the automatic comparison

The original output, its structured law and half of their difference are
outputs of exactly the same tracked image/state automaton. The prescribed
fixed zero padding belongs to the structured terminal output row. No
transition map or transition entry is changed by centering this row.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

namespace OutputLaw

/-- Paper: b:aut-comparison, b:aut-law. Expectation against the
actual finite probability law preserves the original uniform output bound. -/
theorem norm_expectation_le {A : Type*} [Fintype A] (law : OutputLaw A)
    (test : A → ℂ) (B : ℝ) (htest : ∀ a, ‖test a‖ ≤ B) :
    ‖law.expectation test‖ ≤ B := by
  calc
    ‖law.expectation test‖ ≤ ∑ a : A, ‖(law.mass a : ℂ) * test a‖ := norm_sum_le _ _
    _ = ∑ a : A, law.mass a * ‖test a‖ := by
      apply Finset.sum_congr rfl
      intro a _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (law.nonnegative a)]
    _ ≤ ∑ a : A, law.mass a * B :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (htest a) (law.nonnegative a)
    _ = B := by rw [← Finset.sum_mul, law.total_mass, one_mul]

end OutputLaw

/-- The original output row on the actual tracked image/state machine. -/
def comparisonOriginalRow {S A : Type*} (output : S → A) (test : A → ℂ)
    (state : Automaton.ImageState (S := S)) : ℂ :=
  test (output state.val.2)

/-- Paper: b:aut-comparison. The ordinary comparison row has
the original unit bound on every tracked state. -/
theorem norm_comparisonOriginalRow_le_one {S A : Type*}
    (output : S → A) (test : A → ℂ) (htest : ∀ a, ‖test a‖ ≤ 1)
    (state : Automaton.ImageState (S := S)) :
    ‖comparisonOriginalRow output test state‖ ≤ 1 :=
  htest (output state.val.2)

/-- Paper: b:aut-comparison. Reading the original row on the
tracked machine gives exactly the original natural-number output. -/
theorem comparisonOriginalRow_lsdOutput {q : ℕ} {S A : Type*}
    [Fintype S] [DecidableEq S] (M : Automaton q S) (hq : 2 ≤ q)
    (output : S → A) (test : A → ℂ) (n : ℕ) :
    M.tracked.lsdOutput hq (comparisonOriginalRow output test) n =
      test (M.lsdOutput hq output n) := by
  have h := congrArg Prod.snd (M.tracked_run (lsdDigits hq n) M.tracked.initial)
  exact congrArg (fun state => test (output state)) h

namespace ResetFrame

variable {q : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
  {M : Automaton q S} (F : ResetFrame M)

/-- The actual structured row, including the fixed terminal zero padding. -/
def comparisonStructuredRow (hq : 2 ≤ q) (zero : Fin q)
    (output : S → A) (test : A → ℂ) (state : Automaton.ImageState (S := S)) : ℂ :=
  (F.paddedStateLaw hq zero output state).expectation test

/-- Half of the actual ordinary-minus-structured terminal output row.
It is an ordinary bounded output on the same tracked transition machine. -/
def comparisonBalancedRow (hq : 2 ≤ q) (zero : Fin q)
    (output : S → A) (test : A → ℂ) (state : Automaton.ImageState (S := S)) : ℂ :=
  (comparisonOriginalRow output test state -
    F.comparisonStructuredRow hq zero output test state) / 2

/-- Paper: b:aut-comparison. The exact structured terminal row
retains the unit bound, including the prescribed high-zero suffix. -/
theorem norm_comparisonStructuredRow_le_one (hq : 2 ≤ q) (zero : Fin q)
    (output : S → A) (test : A → ℂ) (htest : ∀ a, ‖test a‖ ≤ 1)
    (state : Automaton.ImageState (S := S)) :
    ‖F.comparisonStructuredRow hq zero output test state‖ ≤ 1 :=
  (F.paddedStateLaw hq zero output state).norm_expectation_le test 1 htest

/-- Paper: b:aut-comparison. Half of the actual balanced output
is unit bounded on the unchanged tracked machine. In the first Type-II
group it may therefore be treated as an ordinary automatic output. -/
theorem norm_comparisonBalancedRow_le_one (hq : 2 ≤ q) (zero : Fin q)
    (output : S → A) (test : A → ℂ) (htest : ∀ a, ‖test a‖ ≤ 1)
    (state : Automaton.ImageState (S := S)) :
    ‖F.comparisonBalancedRow hq zero output test state‖ ≤ 1 := by
  have hfirst := norm_comparisonOriginalRow_le_one output test htest state
  have hsecond := F.norm_comparisonStructuredRow_le_one hq zero output test htest state
  have hdifference := norm_sub_le (comparisonOriginalRow output test state)
    (F.comparisonStructuredRow hq zero output test state)
  unfold comparisonBalancedRow
  rw [norm_div]
  have htwo : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
  rw [htwo]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  linarith

/-- Paper: b:aut-comparison. The structured row on the same
tracked machine gives exactly the original one-letter law at every
natural input, with the prescribed finite high-zero padding. -/
theorem comparisonStructuredRow_lsdOutput (hq : 2 ≤ q) (zero : Fin q)
    (output : S → A) (test : A → ℂ) (n : ℕ) :
    M.tracked.lsdOutput hq (F.comparisonStructuredRow hq zero output test) n =
      (F.paddedWordLaw hq zero output (lsdDigits hq n)).expectation test := by
  change (M.tracked.lsdOutput hq (F.paddedStateLaw hq zero output) n).expectation test = _
  rw [F.structured_law_is_finite_state]

/-- Paper: b:aut-comparison. The normalized balanced row is
exactly half the original automatic value minus its original structured
one-letter expectation, at every natural input. -/
theorem comparisonBalancedRow_lsdOutput (hq : 2 ≤ q) (zero : Fin q)
    (output : S → A) (test : A → ℂ) (n : ℕ) :
    M.tracked.lsdOutput hq (F.comparisonBalancedRow hq zero output test) n =
      (test (M.lsdOutput hq output n) -
        (F.paddedWordLaw hq zero output (lsdDigits hq n)).expectation test) / 2 := by
  change (M.tracked.lsdOutput hq (comparisonOriginalRow output test) n -
    M.tracked.lsdOutput hq (F.comparisonStructuredRow hq zero output test) n) / 2 = _
  rw [comparisonOriginalRow_lsdOutput, F.comparisonStructuredRow_lsdOutput]

end ResetFrame
end
end GelfondSarnak.Automata
