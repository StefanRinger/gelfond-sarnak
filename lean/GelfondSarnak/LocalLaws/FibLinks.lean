import GelfondSarnak.LocalLaws.FibStatements
import GelfondSarnak.LocalLaws.MixedStatements

/-!
# Fibonacci geometry: links to the notions of the mixed laws

Paper, Appendix `pisot-laws.tex`, Lemma `cllt:fibonacci-cells`, chain law
(cllt:fibonacci-chain), in the form used by `MixedStatements.lean`: the comparison
model `𝔼₀` of the mixed laws is the golden Markov chain `goldenWordProb` on the digits at the
indices `1, …, H + 1` (digit zero at index one). `FibMixedLinkStatement` identifies the notions of
`MixedStatements.lean` with those of `FibStatements.lean`:
* `mixedPhi = φ`, `zeckDigit y i = fibDigit i y`, `goldenTrans` is `fibTrans` on bits;
* the Haar law of the circle digits `fibCircDigit` at the indices `1, …, H + 1` is
  `goldenWordProb H`, both for cylinders and for integrals of functions of these digits (the
  form in which `mixedModelMeanC` is used).

This file contains only the statement; the proof is in `FibLinksProof.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak.PisotNumeration
open scoped goldenRatio

/-- Bits as digits. -/
def fibBit (b : Bool) : ℕ := if b then 1 else 0

/-- Paper: cllt:fibonacci-cells, (cllt:fibonacci-chain), in the notation of
`MixedStatements.lean`: `mixedPhi = φ`, `zeckDigit = fibDigit`, `goldenTrans = fibTrans` on
bits, and the Haar circle digits at the indices `1, …, H + 1` have the law `goldenWordProb H`
(cylinders, and integrals of functions of these digits). -/
def FibMixedLinkStatement : Prop :=
  mixedPhi = φ ∧ (∀ y i, zeckDigit y i = fibDigit i y) ∧
  (∀ a b : Bool, goldenTrans a b = fibTrans (fibBit a) (fibBit b)) ∧
  (∀ (H : ℕ) (w : Fin (H + 1) → Bool),
    volume {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧
        ∀ i, 1 ≤ i → i ≤ H + 1 → fibCircDigit i x = goldenWordDigit w i} =
      ENNReal.ofReal (goldenWordProb H w)) ∧
  ∀ (H : ℕ) (G : (ℕ → ℕ) → ℂ),
    (∀ δ δ' : ℕ → ℕ, (∀ i, 1 ≤ i → i ≤ H + 1 → δ i = δ' i) → G δ = G δ') →
    ∫ x in Set.Ico (0 : ℝ) 1, G (fun i => fibCircDigit i x) =
      ∑ w : Fin (H + 1) → Bool, (goldenWordProb H w : ℂ) * G (goldenWordDigit w)

end GelfondSarnak.LocalLaws
