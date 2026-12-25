import GelfondSarnak.Transfer.WindowProgressionEstimates
import GelfondSarnak.Transfer.BilinearExceptions
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! # The original window correlations and twist families enter the arithmetic APIs

WindowPreparation already retains the exact product-cutoff correlation.
The bilinear reduction therefore uses that literal correlation directly,
without adding an unnecessary all-inner-interval hypothesis.
-/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Targets Arithmetic

/-- Paper: a:l2-bilinear, b:thm-window-transfer. Bounds for
the actual product-cutoff correlations give the exact Type-II estimate
with the original bad-pair mass and actual column squared norm. -/
theorem typeIIEstimate_of_original_correlation_bounds {X U E Cgood Cbad : ℝ}
    (f : ℕ → ℂ) (hE : 0 ≤ E) (hCgood : 0 ≤ Cgood) (hCbad : 0 ≤ Cbad)
    (hf : ∀ n, ‖f n‖ ≤ 1)
    (hpairs : ∀ (interval : SummationInterval X) (M Y : ℕ),
      1 ≤ M → 1 ≤ Y → U / 2 < (M : ℝ) → U / 2 < (Y : ℝ) →
      X / 4 < (M : ℝ) * (Y : ℝ) → (M : ℝ) * (Y : ℝ) < 2 * X →
      ∃ bad : Finset (ℕ × ℕ), (bad.card : ℝ) ≤ (M : ℝ) ^ 2 * (Cbad * E ^ 2) ∧
        ∀ first ∈ Finset.Ico M (2 * M), ∀ second ∈ Finset.Ico M (2 * M),
          (first, second) ∉ bad →
          ‖rowCorrelation (Finset.Ico Y (2 * Y))
            (productCutoffKernel f (interval.indices : Set ℕ)) first second‖ ≤
              Cgood * Y * E ^ 2) :
    TypeIIEstimate X U E (Cgood + Cbad) f := by
  intro interval M Y hM hY hMU hYU hXY hYX row column hrow
  obtain ⟨bad, hbad, hgood⟩ := hpairs interval M Y hM hY hMU hYU hXY hYX
  have hMcard : (Finset.Ico M (2 * M)).card = M := by simp; omega
  have hYcard : (Finset.Ico Y (2 * Y)).card = Y := by simp; omega
  have hkernel (m : ℕ) (_hm : m ∈ Finset.Ico M (2 * M)) (n : ℕ)
      (_hn : n ∈ Finset.Ico Y (2 * Y)) :
      ‖productCutoffKernel f (interval.indices : Set ℕ) m n‖ ≤ 1 := by
    unfold productCutoffKernel
    split_ifs
    · exact hf _
    · simp
  have hbudget := correlation_budget_of_bad_pairs
    (Finset.Ico M (2 * M)) (Finset.Ico Y (2 * Y))
    (productCutoffKernel f (interval.indices : Set ℕ)) bad
    (show 0 ≤ Cgood * E ^ 2 by positivity) (show 0 ≤ Cbad * E ^ 2 by positivity)
    hkernel (by simpa only [hMcard] using hbad) ?_
  · have hbound := bilinear_l2_normalization
      (Finset.Ico M (2 * M)) (Finset.Ico Y (2 * Y))
      (productCutoffKernel f (interval.indices : Set ℕ)) row column
      (Cgood + Cbad) M Y E (by positivity) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      hE hrow (by convert hbudget using 1 <;> simp only [hMcard, hYcard] <;> ring)
    simpa only [typeIISum, productCutoffKernel, Finset.mem_coe] using hbound
  · intro first hfirst second hsecond hnot
    rw [hYcard]
    convert hgood first hfirst second hsecond hnot using 1 <;> ring

/-- Paper: a:weight-transfer, b:thm-window-transfer. The
original twist allowance contains every additional linear Fourier phase. -/
theorem windowTwist_add_linear_natDegree_le {twistDegree : ℕ} (hdegree : 1 ≤ twistDegree)
    (twist : Polynomial ℝ) (htwist : twist.natDegree ≤ twistDegree) (theta : ℝ) :
    (twist + Polynomial.C theta * Polynomial.X).natDegree ≤ twistDegree := by
  apply Polynomial.natDegree_add_le_of_degree_le htwist
  exact ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le).trans hdegree

/-- Paper: b:thm-window-transfer. Linear twisting is exact even
at the original dyadic zero extension. -/
theorem windowTwistedSequence_add_linear (X : ℝ) (sequence : ℝ → ℕ → ℂ)
    (twist : Polynomial ℝ) (theta : ℝ) :
    windowTwistedSequence X sequence (twist + Polynomial.C theta * Polynomial.X) =
      fun n => windowTwistedSequence X sequence twist n * e (theta * (n : ℝ)) := by
  funext n
  unfold windowTwistedSequence
  split_ifs
  · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, e_add]
    ring
  · simp

/-- Paper: a:weight-transfer, b:thm-window-transfer. A genuine
uniform family of Type-I and Type-II bounds gives both unchanged norm
interfaces on every progression. This is the arithmetic implication;
its Type-I/II premises are supplied separately by local substitution. -/
theorem window_progression_estimates_of_twists {X U E C : ℝ}
    {twistDegree : ℕ} (hdegree : 1 ≤ twistDegree)
    (sequence : ℝ → ℕ → ℂ) (hX : 0 ≤ X) (hE : 0 ≤ E) (hC : 0 ≤ C)
    (hestimates : ∀ twist : Polynomial ℝ, twist.natDegree ≤ twistDegree →
      TypeIEstimate X U E C (windowTwistedSequence X sequence twist) ∧
      TypeIIEstimate X U E C (windowTwistedSequence X sequence twist))
    (twist : Polynomial ℝ) (htwist : twist.natDegree ≤ twistDegree)
    (d : ℕ) [NeZero d] (a : ZMod d) :
    TypeIEstimate X U E C (windowProgressionSequence X sequence twist d a) ∧
    TypeIIEstimate X U E C (windowProgressionSequence X sequence twist d a) := by
  have hlinear (theta : ℝ) := hestimates
    (twist + Polynomial.C theta * Polynomial.X)
    (windowTwist_add_linear_natDegree_le hdegree twist htwist theta)
  simp only [windowTwistedSequence_add_linear] at hlinear
  exact ⟨typeIEstimate_progression_mask _ hX hE hC (fun theta => (hlinear theta).1) d a,
    typeIIEstimate_progression_mask _ hE (fun theta => (hlinear theta).2) d a⟩

end GelfondSarnak.Transfer
