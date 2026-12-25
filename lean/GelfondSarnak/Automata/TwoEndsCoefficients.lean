import GelfondSarnak.Automata.TwoEndsApproximation
import GelfondSarnak.Automata.ProgressionIntervalFibres
import GelfondSarnak.Automata.HighPrefixDigits
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import GelfondSarnak.Automata.LowResetWords
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import GelfondSarnak.Automata.PolynomialMonotonicity
import GelfondSarnak.Automata.PolynomialLeadingApproximation
import Mathlib.Data.Nat.Log

/-!
# Actual bounded coefficients of the two-ends approximation

A coefficient is chosen from the original finite value fibre when that
fibre contains a good value and is zero otherwise. The exact two-ends
law proves agreement at every original good input. Each coefficient has
norm at most one before any arithmetic cancellation is invoked.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical

namespace ResetFrame

variable {q : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
  {M : Automaton q S} (F : ResetFrame M)

/-- A genuine good natural value in one original low-residue/high-word fibre. -/
def TwoEndsWitness (hq : 2 ≤ q) (W L T : ℕ)
    (residue : ZMod (F.incrementOrder hq * q ^ L)) (high : Fin (q ^ T)) (n : ℕ) : Prop :=
  n < q ^ W ∧ (n : ZMod (F.incrementOrder hq * q ^ L)) = residue ∧
    n / q ^ (W - T) = high.val ∧
    ¬ lowResetResidue (by omega : 0 < q) F.resetDigits L (n : ZMod (q ^ L)) ∧
    ¬ AvoidsReset F.resetDigits (highDigitWord (by omega : 0 < q) W T n)

/-- The original bounded structured coefficient of one actual finite fibre. -/
def twoEndsCoefficient (hq : 2 ≤ q) (output : S → A) (test : A → ℂ) (W L T : ℕ)
    (residue : ZMod (F.incrementOrder hq * q ^ L)) (high : Fin (q ^ T)) : ℂ :=
  if h : ∃ n, F.TwoEndsWitness hq W L T residue high n then
    (F.paddedWordLaw hq ⟨0, by omega⟩ output
      (fixedLSDWord (by omega) W (Classical.choose h))).expectation test
  else 0

/-- Paper: thm:automatic-orbit. Each actual two-ends
coefficient satisfies the original output bound, even if its fibre is empty. -/
theorem norm_twoEndsCoefficient_le_one (hq : 2 ≤ q) (output : S → A) (test : A → ℂ)
    (htest : ∀ a, ‖test a‖ ≤ 1) (W L T : ℕ)
    (residue : ZMod (F.incrementOrder hq * q ^ L)) (high : Fin (q ^ T)) :
    ‖F.twoEndsCoefficient hq output test W L T residue high‖ ≤ 1 := by
  unfold twoEndsCoefficient
  split_ifs
  · exact OutputLaw.norm_expectation_le _ test 1 htest
  · norm_num

/-- Paper: thm:automatic-orbit. The coefficient selected
from a finite actual fibre equals the original structured expectation at
every good member of that fibre. -/
theorem twoEndsCoefficient_eq_of_witness (hq : 2 ≤ q) (output : S → A) (test : A → ℂ)
    (W L T : ℕ) (hLT : L + T ≤ W)
    (residue : ZMod (F.incrementOrder hq * q ^ L)) (high : Fin (q ^ T))
    (n : ℕ) (hn : F.TwoEndsWitness hq W L T residue high n) :
    F.twoEndsCoefficient hq output test W L T residue high =
      (F.paddedWordLaw hq ⟨0, by omega⟩ output (fixedLSDWord (by omega) W n)).expectation test := by
  have hex : ∃ n, F.TwoEndsWitness hq W L T residue high n := ⟨n, hn⟩
  rw [twoEndsCoefficient, dif_pos hex]
  have hm := Classical.choose_spec hex
  obtain ⟨hnfit, hnresidue, hnhigh, hnlow, hnhighGood⟩ := hn
  obtain ⟨hmfit, hmresidue, hmhigh, _hmlow, _hmhighGood⟩ := hm
  have hlaw := F.paddedWordLaw_fixed_eq_of_two_end_data hq ⟨0, by omega⟩ output
    W L T n (Classical.choose hex) hLT hnfit hmfit
    (hnresidue.trans hmresidue.symm) (hnhigh.trans hmhigh.symm) hnlow hnhighGood
  exact congrArg (fun law : OutputLaw A => law.expectation test) hlaw.symm

/-- The original structured natural output, with its prescribed padding. -/
def structuredNaturalOutput (hq : 2 ≤ q) (output : S → A) (test : A → ℂ) (n : ℕ) : ℂ :=
  (F.paddedWordLaw hq ⟨0, by omega⟩ output (lsdDigits hq n)).expectation test

end ResetFrame
end
end GelfondSarnak.Automata
