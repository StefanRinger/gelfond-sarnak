import GelfondSarnak.Automata.CenteredInsertion
import GelfondSarnak.Automata.ComparisonOutputs
import Mathlib.Tactic.Ring

/-!
# Unit-bounded actual terminal rows after centered insertion

The factor two is retained exactly. The prescribed zero suffix belongs
to the terminal row, and the selected transition remains the original
centered window entry on the original tracked automaton.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

namespace Automaton

variable {q : ℕ} {S A : Type*} (M : Automaton q S)

/-- Paper: b:aut-comparison. Every zero-invariant output
is unchanged by the literal prescribed finite high-zero suffix. -/
theorem output_run_replicate (zero : Fin q) (output : S → A)
    (hzero : ∀ s, output (M.step zero s) = output s) (k : ℕ) (s : S) :
    output (M.run (List.replicate k zero) s) = output s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ, M.run_cons, ih, hzero]

end Automaton

namespace ResetFrame

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
  {M : Automaton q S} (F : ResetFrame M)

/-- Paper: b:aut-centred-insertion. The normalized actual
balanced output expands with exactly one selected centered entry and
the original boundary row divided by two. -/
theorem centered_insertion_half (hq : 2 ≤ q) (output : S → ℂ)
    (incoming : Automaton.ImageState (S := S)) (selected higher : List (Fin q)) :
    F.higherBalancedOutput hq output higher (M.tracked.run selected incoming) / 2 =
      ∑ outgoing, F.centeredWindowEntry hq incoming outgoing selected *
        (F.centeredBoundaryOutput (fun x => output (M.run higher x.val.2))
          (F.higherBalancedOutput hq output higher) outgoing / 2) := by
  rw [F.centered_insertion, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro outgoing _
  ring

/-- Paper: b:aut-comparison. Every actual normalized boundary
row is unit bounded, including the nonminimal-exit branch. -/
theorem norm_centeredBoundaryOutput_half_le_one (hq : 2 ≤ q) (output : S → ℂ)
    (hout : ∀ s, ‖output s‖ ≤ 1) (higher : List (Fin q))
    (x : Automaton.ImageState (S := S)) :
    ‖F.centeredBoundaryOutput (fun y => output (M.run higher y.val.2))
      (F.higherBalancedOutput hq output higher) x / 2‖ ≤ 1 := by
  have hrow : ‖F.centeredBoundaryOutput (fun y => output (M.run higher y.val.2))
      (F.higherBalancedOutput hq output higher) x‖ ≤ 2 := by
    unfold centeredBoundaryOutput
    split_ifs
    · exact (hout _).trans (by norm_num)
    · exact F.norm_higherBalancedOutput_le_two hq output hout higher x
  rw [norm_div]
  have htwo : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
  rw [htwo]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  simpa only [one_mul] using hrow

variable {A : Type*} [Fintype A]

/-- Paper: b:aut-comparison. Expectation against the actual
output law agrees exactly with the corresponding scalar state mean. -/
theorem stateLaw_expectation_eq_stateOutputMean (hq : 2 ≤ q)
    (output : S → A) (test : A → ℂ) (x : Automaton.ImageState (S := S)) :
    (F.stateLaw hq output x).expectation test =
      F.stateOutputMean hq (test ∘ output) x := by
  unfold stateOutputMean stateLaw
  split_ifs <;> simp only [F.framedLaw_expectation,
    OutputLaw.pointMass_expectation, Function.comp_apply]
  rfl

/-- Paper: b:aut-comparison. The padded balanced terminal
row used in the comparison is exactly half the balanced higher-word
output used by the selected centered insertion. -/
theorem higherBalancedOutput_padded_eq_comparisonBalancedRow (hq : 2 ≤ q)
    (zero : Fin q) (output : S → A) (test : A → ℂ)
    (hzero : ∀ s, output (M.step zero s) = output s)
    (higher : List (Fin q)) (x : Automaton.ImageState (S := S)) :
    F.higherBalancedOutput hq (test ∘ output)
        (higher ++ List.replicate (Fintype.card S) zero) x / 2 =
      F.comparisonBalancedRow hq zero output test (M.tracked.run higher x) := by
  unfold higherBalancedOutput comparisonBalancedRow comparisonStructuredRow
    comparisonOriginalRow paddedStateLaw
  rw [M.tracked.run_append, F.stateLaw_expectation_eq_stateOutputMean]
  have hstate := congrArg Prod.snd (M.tracked_run higher x)
  change (M.tracked.run higher x).val.2 = M.run higher x.val.2 at hstate
  rw [hstate]
  simp only [Function.comp_apply, M.run_append,
    M.output_run_replicate zero output hzero]

/-- The actual unit-bounded boundary row after the one selected insertion,
including the original fixed zero padding and the nonminimal branch. -/
def selectedComparisonBoundaryRow (hq : 2 ≤ q) (zero : Fin q)
    (output : S → A) (test : A → ℂ) (higher : List (Fin q))
    (x : Automaton.ImageState (S := S)) : ℂ :=
  F.centeredBoundaryOutput
    (fun y => (test ∘ output) (M.run (higher ++ List.replicate (Fintype.card S) zero) y.val.2))
    (F.higherBalancedOutput hq (test ∘ output)
      (higher ++ List.replicate (Fintype.card S) zero)) x / 2

/-- Paper: b:aut-comparison. The actual selected boundary row
has modulus at most one, uniformly in every higher word and pair. -/
theorem norm_selectedComparisonBoundaryRow_le_one (hq : 2 ≤ q) (zero : Fin q)
    (output : S → A) (test : A → ℂ) (htest : ∀ a, ‖test a‖ ≤ 1)
    (higher : List (Fin q)) (x : Automaton.ImageState (S := S)) :
    ‖F.selectedComparisonBoundaryRow hq zero output test higher x‖ ≤ 1 :=
  F.norm_centeredBoundaryOutput_half_le_one hq (test ∘ output)
    (fun s => htest (output s)) (higher ++ List.replicate (Fintype.card S) zero) x

/-- Paper: b:aut-centred-insertion, b:aut-comparison. The actual
padded normalized balanced comparison output has an exact finite
boundary expansion with precisely one selected centered window entry.
The higher word and fixed zero padding occur only in the terminal row. -/
theorem comparisonBalancedRow_at_selected_boundary (hq : 2 ≤ q) (zero : Fin q)
    (output : S → A) (test : A → ℂ)
    (hzero : ∀ s, output (M.step zero s) = output s)
    (incoming : Automaton.ImageState (S := S)) (selected higher : List (Fin q)) :
    F.comparisonBalancedRow hq zero output test
        (M.tracked.run (selected ++ higher) incoming) =
      ∑ outgoing, F.centeredWindowEntry hq incoming outgoing selected *
        F.selectedComparisonBoundaryRow hq zero output test higher outgoing := by
  rw [M.tracked.run_append,
    ← F.higherBalancedOutput_padded_eq_comparisonBalancedRow
      hq zero output test hzero higher (M.tracked.run selected incoming)]
  exact F.centered_insertion_half hq (test ∘ output) incoming selected
    (higher ++ List.replicate (Fintype.card S) zero)

end ResetFrame
end
end GelfondSarnak.Automata
