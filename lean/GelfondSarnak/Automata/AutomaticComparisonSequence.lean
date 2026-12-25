import GelfondSarnak.Automata.ComparisonProducts
import GelfondSarnak.Targets.WindowTransfer

/-!
# The actual automatic product difference and its arithmetic conclusion

The scalar terminal output is evaluated against the true structured law
on the finite state alphabet. Negative digital arguments are omitted by
the original zero extension. Normalizing the product difference by two
makes the shared window-transfer unit bound literal.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open Targets
open scoped BigOperators

variable {q s : ℕ} {S : Fin s → Type*}
  [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
  {M : ∀ j, Automaton q (S j)} (frames : ∀ j, ResetFrame (M j))

/-- The literal half-difference of the original automatic product and
the product of its structured one-letter expectations, with the original
zero extension at undefined negative digital inputs. -/
def automaticComparisonSequence (hq : 2 ≤ q) (input : AdmissibleInput)
    (position : Fin s → ℕ) (output : ∀ j, S j → ℂ) (n : ℕ) : ℂ :=
  if ∀ j, 0 ≤ Int.floor (input.eval ((n + position j : ℕ) : ℝ)) then
    comparisonDifference
      (fun j => (M j).lsdOutput hq (output j)
        (Int.floor (input.eval ((n + position j : ℕ) : ℝ))).toNat)
      (fun j => ((frames j).paddedWordLaw hq (⟨0, by omega⟩ : Fin q) (fun state : S j => state)
        (lsdDigits hq (Int.floor (input.eval ((n + position j : ℕ) : ℝ))).toNat)).expectation (output j))
  else 0

/-- Paper: b:aut-comparison. The actual normalized automatic
product difference has the uniform unit bound required by the shared
window-transfer interface, before every input scale and index. -/
theorem norm_automaticComparisonSequence_le_one (hq : 2 ≤ q) (input : AdmissibleInput)
    (position : Fin s → ℕ) (output : ∀ j, S j → ℂ)
    (houtput : ∀ j state, ‖output j state‖ ≤ 1) (n : ℕ) :
    ‖automaticComparisonSequence frames hq input position output n‖ ≤ 1 := by
  unfold automaticComparisonSequence
  split_ifs
  · exact norm_comparisonDifference_le_one _ _
      (fun j => houtput j _) (fun j => OutputLaw.norm_expectation_le _ _ 1 (houtput j))
  · simp

/-- Paper: b:aut-comparison. Undoing the factor-two
normalization recovers exactly the stated original product difference
at every index where all original digital arguments are defined. -/
theorem twice_automaticComparisonSequence (hq : 2 ≤ q) (input : AdmissibleInput)
    (position : Fin s → ℕ) (output : ∀ j, S j → ℂ) (n : ℕ)
    (hdefined : ∀ j, 0 ≤ Int.floor (input.eval ((n + position j : ℕ) : ℝ))) :
    2 * automaticComparisonSequence frames hq input position output n =
      (∏ j, (M j).lsdOutput hq (output j)
        (Int.floor (input.eval ((n + position j : ℕ) : ℝ))).toNat) -
      ∏ j, ((frames j).paddedWordLaw hq (⟨0, by omega⟩ : Fin q) (fun state : S j => state)
        (lsdDigits hq (Int.floor (input.eval ((n + position j : ℕ) : ℝ))).toNat)).expectation (output j) := by
  simp only [automaticComparisonSequence, if_pos hdefined, comparisonDifference]
  ring

/-- The full arithmetic comparison target, with its original five
weights, arbitrary progression/interval cut and bounded-degree twists.
The sequence is normalized by two; the displayed sum restores it. -/
def AutomaticComparisonConclusion (sequence : ℕ → ℂ) (twistDegree : ℕ) : Prop :=
  ∃ (saving constant : ℝ) (threshold : ℕ), 0 < saving ∧ 0 < constant ∧ 2 ≤ threshold ∧
    ∀ N : ℕ, threshold ≤ N → ∀ twist : Polynomial ℝ, twist.natDegree ≤ twistDegree →
      ∀ (cut : ProgressionCut) (weight : ArithmeticWeight),
        ‖∑ n ∈ cut.indices N, (weight.value n : ℂ) * (2 * sequence n) * e (twist.eval (n : ℝ))‖ ≤
          constant * Real.rpow (N : ℝ) (1 - saving) /
            (if weight = .prime then Real.log (N : ℝ) else 1)

/-- Paper: b:aut-comparison. The shared global window
conclusion for one fixed actual sequence gives the exact unnormalized
automatic comparison target, preserving the prime logarithm and all
progression, interval and twist quantifiers. This is the arithmetic step; the
configurations are constructed elsewhere. -/
theorem automaticComparisonConclusion_of_windowGlobalConclusion
    (sequence : ℕ → ℂ) (twistDegree : ℕ)
    (hwindow : WindowGlobalConclusion (fun _ n => sequence n) twistDegree) :
    AutomaticComparisonConclusion sequence twistDegree := by
  obtain ⟨saving, constant, threshold, hsaving, hconstant, hthreshold, hbound⟩ := hwindow
  refine ⟨saving, 2 * constant, threshold, hsaving, mul_pos (by norm_num) hconstant, hthreshold, ?_⟩
  intro N hN twist htwist cut weight
  have hsum : (∑ n ∈ cut.indices N,
      (weight.value n : ℂ) * (2 * sequence n) * e (twist.eval (n : ℝ))) =
      2 * windowGlobalSum (fun _ n => sequence n) twist cut weight N := by
    rw [windowGlobalSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have hnpos : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    simp only [windowDyadicSequence, if_neg (by omega : n ≠ 0)]
    ring
  rw [hsum, norm_mul]
  have htwo : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
  rw [htwo]
  have h := mul_le_mul_of_nonneg_left (hbound N hN twist htwist cut weight) (by norm_num : (0 : ℝ) ≤ 2)
  convert h using 1 <;> ring

end
end GelfondSarnak.Automata
