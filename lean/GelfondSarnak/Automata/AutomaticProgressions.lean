import GelfondSarnak.Automata.ProgressionFourierSaving
import GelfondSarnak.Automata.FixedNaturalOutputs

/-!
# Uniform progression sums of the actual automatic-minus-structured output

The one-window centered expansion is applied to the actual fixed digit
word and its prescribed terminal zero padding. Finite terminal states
are summed with their original bounded coefficients. The final theorem
keeps the original natural automatic output and its original padded
one-letter law, uniformly over every progression segment.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

namespace ResetFrame

variable {q : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
  {M : Automaton q S} (F : ResetFrame M)

/-- Paper: b:aut-progressions. The actual natural output minus
its prescribed structured expectation has one exact full-window centered
expansion. Its finite terminal row does not depend on the input integer. -/
theorem naturalDifference_eq_fullCenteredWindow (hq : 2 ≤ q)
    (output : S → A) (test : A → ℂ)
    (hzero : ∀ s, output (M.step ⟨0, by omega⟩ s) = output s)
    (digitLength n : ℕ) (hn : n < q ^ digitLength) :
    test (M.lsdOutput hq output n) -
        (F.paddedWordLaw hq ⟨0, by omega⟩ output (lsdDigits hq n)).expectation test =
      2 * ∑ outgoing : Automaton.ImageState (S := S),
        F.centeredWindowEntry hq M.tracked.initial outgoing
          (fixedLSDWord (q := q) (by omega) digitLength n) *
          F.selectedComparisonBoundaryRow hq ⟨0, by omega⟩ output test [] outgoing := by
  have h := F.comparisonBalancedRow_at_selected_boundary hq ⟨0, by omega⟩
    output test hzero M.tracked.initial
    (fixedLSDWord (q := q) (by omega) digitLength n) []
  simp only [List.append_nil] at h
  rw [F.comparisonBalancedRow_fixedLSDWord hq output test hzero digitLength n hn,
    F.comparisonBalancedRow_lsdOutput] at h
  calc
    _ = 2 * ((test (M.lsdOutput hq output n) -
        (F.paddedWordLaw hq ⟨0, by omega⟩ output (lsdDigits hq n)).expectation test) / 2) := by ring
    _ = _ := by rw [h]

/-- Paper: b:aut-progressions. The original automatic output
minus its actual structured one-letter expectation has a uniform power
saving on every original progression segment inside `[0,q^l)`. The step
need not be coprime to the base or the modulus. No GRH, comparison,
transfer or correlation estimate is an input to this theorem. -/
theorem automatic_progressions (hq : 2 ≤ q) (output : S → A) (test : A → ℂ)
    (htest : ∀ a, ‖test a‖ ≤ 1)
    (hzero : ∀ s, output (M.step ⟨0, by omega⟩ s) = output s) :
    ∃ saving constant : ℝ, 0 < saving ∧ 0 < constant ∧
      ∀ (digitLength start step length : ℕ), 0 < step →
        (∀ n < length, start + step * n < q ^ digitLength) →
        ‖∑ n ∈ Finset.range length,
          (test (M.lsdOutput hq output (start + step * n)) -
            (F.paddedWordLaw hq ⟨0, by omega⟩ output
              (lsdDigits hq (start + step * n))).expectation test)‖ ≤
          constant * ((q : ℝ) ^ digitLength) ^ (1 - saving) := by
  obtain ⟨saving, constant, hsaving, hconstant, hentry⟩ :=
    F.exists_centeredEntry_progression_bound hq
  refine ⟨saving, 2 * ((Fintype.card (Automaton.ImageState (S := S)) : ℝ) + 1) * constant,
    hsaving, by positivity, ?_⟩
  intro digitLength start step length hstep hinside
  let coefficient : Automaton.ImageState (S := S) → ℂ :=
    F.selectedComparisonBoundaryRow hq ⟨0, by omega⟩ output test []
  let entry : ℕ → Automaton.ImageState (S := S) → ℂ := fun n outgoing =>
    F.centeredWindowEntry hq M.tracked.initial outgoing
      (fixedLSDWord (q := q) (by omega) digitLength (start + step * n))
  have hcoefficient (outgoing : Automaton.ImageState (S := S)) :
      ‖coefficient outgoing‖ ≤ 1 :=
    F.norm_selectedComparisonBoundaryRow_le_one hq ⟨0, by omega⟩ output test htest [] outgoing
  have hinitial : M.HasImageHistory M.tracked.initial := ⟨[], M.image_nil Finset.univ⟩
  have hsumEntry (outgoing : Automaton.ImageState (S := S)) :
      ‖∑ n ∈ Finset.range length, entry n outgoing‖ ≤
        constant * ((q : ℝ) ^ digitLength) ^ (1 - saving) :=
    hentry digitLength M.tracked.initial outgoing hinitial start step length hstep hinside
  have hexpansion : (∑ n ∈ Finset.range length,
      (test (M.lsdOutput hq output (start + step * n)) -
        (F.paddedWordLaw hq ⟨0, by omega⟩ output
          (lsdDigits hq (start + step * n))).expectation test)) =
      2 * ∑ outgoing : Automaton.ImageState (S := S),
        (∑ n ∈ Finset.range length, entry n outgoing) * coefficient outgoing := by
    calc
      _ = ∑ n ∈ Finset.range length, 2 * ∑ outgoing : Automaton.ImageState (S := S),
          entry n outgoing * coefficient outgoing := by
        apply Finset.sum_congr rfl
        intro n hn
        exact F.naturalDifference_eq_fullCenteredWindow hq output test hzero digitLength
          (start + step * n) (hinside n (Finset.mem_range.mp hn))
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp_rw [Finset.sum_mul]
  rw [hexpansion, norm_mul, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
  calc
    _ ≤ 2 * ∑ outgoing : Automaton.ImageState (S := S),
        ‖(∑ n ∈ Finset.range length, entry n outgoing) * coefficient outgoing‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
    _ ≤ 2 * ∑ _outgoing : Automaton.ImageState (S := S),
        constant * ((q : ℝ) ^ digitLength) ^ (1 - saving) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro outgoing houtgoing
      rw [norm_mul]
      simpa only [mul_one] using mul_le_mul (hsumEntry outgoing) (hcoefficient outgoing)
        (norm_nonneg _) (by positivity)
    _ = 2 * (Fintype.card (Automaton.ImageState (S := S)) : ℝ) *
        (constant * ((q : ℝ) ^ digitLength) ^ (1 - saving)) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      have hnonnegative : 0 ≤ constant * ((q : ℝ) ^ digitLength) ^ (1 - saving) := by positivity
      nlinarith

end ResetFrame

namespace Automaton

variable {q : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
  (M : Automaton q S)

/-- Paper: b:aut-progressions. Every original finite automaton
with zero-invariant output has the progression power saving for the
actual structured law of its constructed reset frame. Existence of the
frame is a proved finite theorem, not an additional hypothesis. -/
theorem automatic_progressions (hq : 2 ≤ q) (output : S → A) (test : A → ℂ)
    (htest : ∀ a, ‖test a‖ ≤ 1)
    (hzero : ∀ s, output (M.step ⟨0, by omega⟩ s) = output s) :
    ∃ saving constant : ℝ, 0 < saving ∧ 0 < constant ∧
      ∀ (digitLength start step length : ℕ), 0 < step →
        (∀ n < length, start + step * n < q ^ digitLength) →
        ‖∑ n ∈ Finset.range length,
          (test (M.lsdOutput hq output (start + step * n)) -
            ((M.resetFrame (by omega)).paddedWordLaw hq ⟨0, by omega⟩ output
              (lsdDigits hq (start + step * n))).expectation test)‖ ≤
          constant * ((q : ℝ) ^ digitLength) ^ (1 - saving) :=
  (M.resetFrame (by omega)).automatic_progressions hq output test htest hzero

end Automaton
end
end GelfondSarnak.Automata
