import GelfondSarnak.Automata.CenteredBoundaryNormalization
import GelfondSarnak.Automata.FixedLSDWords

/-!
# Actual natural outputs on sufficiently long fixed words

The canonical natural digit word differs from its sufficiently long fixed
window word only by literal high zero digits. The original output and the
whole prescribed structured law are invariant under that extra padding.
Consequently the original balanced natural output is the same row used
by the exact window-boundary expansion.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical

/-- Paper: b:aut-comparison. The canonical digit word fits
inside every original fixed window range containing its natural input. -/
theorem lsdDigits_length_le_of_lt {q : ℕ} (hq : 2 ≤ q) (length n : ℕ)
    (hn : n < q ^ length) : (lsdDigits hq n).length ≤ length := by
  induction length generalizing n with
  | zero =>
    have hnzero : n = 0 := by simpa using hn
    simp [hnzero]
  | succ length ih =>
    by_cases hnzero : n = 0
    · simp [hnzero]
    · have hdiv : n / q < q ^ length := by
        apply (Nat.div_lt_iff_lt_mul (by omega : 0 < q)).mpr
        simpa only [pow_succ] using hn
      rw [lsdDigits, dif_neg hnzero, List.length_cons]
      exact Nat.succ_le_succ (ih _ hdiv)

/-- Paper: b:aut-comparison. The actual sufficiently long
fixed word is the canonical natural input followed by exactly its missing
number of high zero digits. -/
theorem fixedLSDWord_eq_lsdDigits_append_zeroes {q : ℕ} (hq : 2 ≤ q)
    (length n : ℕ) (hn : n < q ^ length) :
    fixedLSDWord (q := q) (by omega) length n =
      lsdDigits hq n ++ List.replicate (length - (lsdDigits hq n).length)
        (⟨0, by omega⟩ : Fin q) := by
  apply fixedLSDWord_eq_of_exact_value hq
  · simp only [List.length_append, List.length_replicate]
    exact Nat.add_sub_of_le (lsdDigits_length_le_of_lt hq length n hn)
  · simp only [lsdWordValue, List.map_append, List.map_replicate,
      Nat.ofDigits_append_replicate_zero, lsdDigits_value]

namespace Automaton

variable {q : ℕ} {S A : Type*} (M : Automaton q S)

/-- Paper: b:aut-comparison. Reading the original output on
the real fixed-window word gives exactly its original natural value. -/
theorem output_fixedLSDWord_eq_lsdOutput (hq : 2 ≤ q)
    (output : S → A) (hzero : ∀ s, output (M.step ⟨0, by omega⟩ s) = output s)
    (length n : ℕ) (hn : n < q ^ length) :
    output (M.run (fixedLSDWord (q := q) (by omega) length n) M.initial) =
      M.lsdOutput hq output n := by
  rw [fixedLSDWord_eq_lsdDigits_append_zeroes hq length n hn, M.run_append]
  exact M.output_run_replicate ⟨0, by omega⟩ output hzero _ _

end Automaton

namespace ResetFrame

variable {q : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
  {M : Automaton q S} (F : ResetFrame M)

/-- Paper: b:aut-comparison. At every actual word the
structured terminal row is exactly the prescribed padded word law. -/
theorem comparisonStructuredRow_tracked_word (hq : 2 ≤ q) (zero : Fin q)
    (output : S → A) (test : A → ℂ) (word : List (Fin q)) :
    F.comparisonStructuredRow hq zero output test (M.tracked.run word M.tracked.initial) =
      (F.paddedWordLaw hq zero output word).expectation test := by
  unfold comparisonStructuredRow paddedStateLaw paddedWordLaw
  rw [← M.tracked.run_append, F.stateLaw_tracked_run]

/-- Paper: b:aut-comparison. The whole original structured
law is unchanged when the canonical natural word is replaced by its
sufficiently long original fixed-window word. -/
theorem paddedWordLaw_fixedLSDWord (hq : 2 ≤ q) (output : S → A)
    (hzero : ∀ s, output (M.step ⟨0, by omega⟩ s) = output s)
    (length n : ℕ) (hn : n < q ^ length) :
    F.paddedWordLaw hq ⟨0, by omega⟩ output
        (fixedLSDWord (q := q) (by omega) length n) =
      F.paddedWordLaw hq ⟨0, by omega⟩ output (lsdDigits hq n) := by
  rw [fixedLSDWord_eq_lsdDigits_append_zeroes hq length n hn]
  exact F.paddedWordLaw_append_zeroes hq ⟨0, by omega⟩ output hzero _ _

/-- Paper: b:aut-comparison. The actual structured row on the
fixed-window word equals its original natural-number output. -/
theorem comparisonStructuredRow_fixedLSDWord (hq : 2 ≤ q) (output : S → A)
    (test : A → ℂ) (hzero : ∀ s, output (M.step ⟨0, by omega⟩ s) = output s)
    (length n : ℕ) (hn : n < q ^ length) :
    F.comparisonStructuredRow hq ⟨0, by omega⟩ output test
        (M.tracked.run (fixedLSDWord (q := q) (by omega) length n) M.tracked.initial) =
      M.tracked.lsdOutput hq (F.comparisonStructuredRow hq ⟨0, by omega⟩ output test) n := by
  rw [F.comparisonStructuredRow_tracked_word,
    F.paddedWordLaw_fixedLSDWord hq output hzero length n hn,
    F.comparisonStructuredRow_lsdOutput]

/-- Paper: b:aut-comparison. Half of the actual balanced
natural output is exactly the terminal row on every sufficiently long
fixed word, with no extra analytic or transfer premise. -/
theorem comparisonBalancedRow_fixedLSDWord (hq : 2 ≤ q) (output : S → A)
    (test : A → ℂ) (hzero : ∀ s, output (M.step ⟨0, by omega⟩ s) = output s)
    (length n : ℕ) (hn : n < q ^ length) :
    F.comparisonBalancedRow hq ⟨0, by omega⟩ output test
        (M.tracked.run (fixedLSDWord (q := q) (by omega) length n) M.tracked.initial) =
      M.tracked.lsdOutput hq (F.comparisonBalancedRow hq ⟨0, by omega⟩ output test) n := by
  have horiginal : comparisonOriginalRow output test
      (M.tracked.run (fixedLSDWord (q := q) (by omega) length n) M.tracked.initial) =
      test (M.lsdOutput hq output n) := by
    change test (output (M.tracked.run _ _).val.2) = _
    rw [M.tracked_run]
    exact congrArg test (M.output_fixedLSDWord_eq_lsdOutput hq output hzero length n hn)
  rw [comparisonBalancedRow, horiginal,
    F.comparisonStructuredRow_fixedLSDWord hq output test hzero length n hn,
    F.comparisonStructuredRow_lsdOutput, F.comparisonBalancedRow_lsdOutput]

end ResetFrame

end
end GelfondSarnak.Automata
