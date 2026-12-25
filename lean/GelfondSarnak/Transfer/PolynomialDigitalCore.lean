import GelfondSarnak.Transfer.PolynomialSignTransfer
import GelfondSarnak.Transfer.PolynomialStageTruncation
import GelfondSarnak.Transfer.GlobalPhaseIdentity

/-! # Selected stages give the exact original digital sum -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators ComplexConjugate

namespace GelfondSarnak.Transfer
open Polynomial PolynomialRows Targets Parameters TestGeometry Filter

/-- Paper: b:sp-pol, b:sp-trans, b:glob-coefficient-uniformity. Bounds at independently selected
actual stages give the original digital sum with the fixed sign-cell factor. This is the finite part
of the argument; its stage bounds and floor bounds are supplied by the later transfer and uniform
truncation theorems. No positive input or translated input is silently substituted for the common
zero-extended original phase. -/
theorem norm_originalPolynomialPhase_sum_le_of_selected_stages
    {Stage : Type*} {shape : LocalShape} (fixed : LocalFixed shape)
    (scale : Stage → ℝ) (Y : ℝ) (P : ℝ[X]) (hP : P.natDegree = shape.degree)
    (weights : LocalWeights shape) (multiplier : Fin shape.groups → ℝ)
    (hmultiplier : ∀ group, multiplier group ≠ 0)
    (position : LocalLabel shape → ℝ) (twist : ℝ[X])
    (htwist : twist.natDegree ≤ shape.twistDegree)
    (original : Finset ℕ) (horiginal : Set.OrdConnected (original : Set ℕ))
    (hinterval : ∀ n ∈ original, Y ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y)
    (hQ : ∀ stage a, 2 ≤ localBaseRadix fixed (localEpsilon fixed) (scale stage) a)
    (hw : ∀ a j, weights a j 0 = 0)
    (hupper : ∀ stage center, Y ≤ center → center ≤ 2 * Y →
      ∀ label : LocalLabel shape,
        Int.floor (P.eval (multiplier label.1 * center + position label)) <
          (localBaseRadix fixed (localEpsilon fixed) (scale stage) label.2.1 : ℤ) ^
            localUpperHeight fixed (localEpsilon fixed) (scale stage) label.2.1)
    {bound : ℝ} (hbound : 0 ≤ bound)
    (hselected : ∀ (A : ℤ) (L : ℕ),
      (∀ n ∈ Finset.range L,
        Y ≤ ((A + (n : ℤ) : ℤ) : ℝ) ∧ ((A + (n : ℤ) : ℤ) : ℝ) ≤ 2 * Y) →
      ∃ stage : Stage,
        ‖(Y : ℂ)⁻¹ * intervalSum A L (fun n =>
          periodicPolynomialPhase fixed (localEpsilon fixed) (scale stage)
            P weights multiplier position twist (n : ℝ))‖ ≤ bound) :
    ‖(Y : ℂ)⁻¹ *
      ∑ n ∈ original, originalPolynomialPhase shape P weights multiplier position twist (n : ℝ)‖ ≤
      ((2 * (Fintype.card (LocalLabel shape) * shape.degree) + 1 : ℕ) : ℝ) * bound := by
  apply norm_originalPolynomialPhase_sum_le_of_signIntervals P hP.le weights multiplier position twist
    original horiginal Y hbound
  intro index
  have hpiece : ∀ n ∈ Finset.range (originalPolynomialSignLength P multiplier position original index),
      Y ≤ (((originalPolynomialSignStart P multiplier position original index : ℤ) +
        (n : ℤ) : ℤ) : ℝ) ∧
      (((originalPolynomialSignStart P multiplier position original index : ℤ) +
        (n : ℤ) : ℤ) : ℝ) ≤ 2 * Y := by
    intro n hn
    have h := originalPolynomialSignInterval_bounds P multiplier position original horiginal
      hinterval index hn
    exact ⟨h.1, h.2.1⟩
  obtain ⟨stage, hstage⟩ := hselected
    (originalPolynomialSignStart P multiplier position original index : ℤ)
    (originalPolynomialSignLength P multiplier position original index) hpiece
  rw [← periodicPolynomialPhase_signInterval_eq_original fixed (localEpsilon fixed) (scale stage)
    P hP weights multiplier hmultiplier position twist htwist original horiginal index
    (hQ stage) hw (fun n hn label =>
      hupper stage _ (hpiece n hn).1 (hpiece n hn).2 label)]
  exact hstage

end GelfondSarnak.Transfer
