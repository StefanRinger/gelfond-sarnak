import GelfondSarnak.Morphic.Statements
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# MRT Lemma C.1 for the constant function one

Matomäki, Radziwiłł, Tao, *An averaged form of Chowla's conjecture*, Algebra & Number Theory
9 (2015); corrected version arXiv:1503.05121v3, Appendix C, Lemma C.1, inequality (C.1):

"Let `f : ℕ → [−1, 1]` be a multiplicative function, let `x ≥ 100`, and let `χ` be a fixed
Dirichlet character. For `1 ≤ |α| ≤ x`, one has
`𝔻(f, n ↦ χ(n)n^{iα}; x) ≥ (1/4)√(log log x) + O_χ(1)`."

Here `𝔻(f, g; x)² = ∑_{p ≤ x} (1 − Re(f(p) conj(g(p))))/p`. The paper uses (C.1) with `f = 1` in the
proof of `d:weight-spectrum` (equation (d:unique-twist)). The case `f = 1` is proved from
`LambertDigits` as `mrtLemmaC1Unit_holds` in `MorphicInputs/MRTC1Proof.lean`.
-/

set_option autoImplicit false

namespace GelfondSarnak.MorphicInputs

noncomputable section

open scoped ComplexConjugate

/-- `𝔻(f, n ↦ χ(n)n^{iα}; x)² = ∑_{p ≤ x} (1 − Re(f(p) conj(χ(p) p^{iα})))/p`. -/
def charDistSq {q : ℕ} (x : ℝ) (f : ℕ → ℂ) (χ : DirichletCharacter ℂ q) (α : ℝ) : ℝ :=
  ∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime,
    (1 - (f p * conj (χ (p : ZMod q) *
      Complex.exp (((α * Real.log p : ℝ) : ℂ) * Complex.I))).re) / p

/-- Divergence form of (C.1) for `f = 1`, the only case that the paper uses (equation (d:unique-twist)):
for every fixed Dirichlet character `ψ` (modulus `q ≥ 1`) and every bound `M`, eventually in `x`
one has `𝔻(1, ψ(n)n^{iα}; x)² > M` for all `1 ≤ |α| ≤ x`. It is proved from
`LambertDigits` (`mrtLemmaC1Unit_holds`, `MRTC1Proof.lean`). -/
def MRTLemmaC1Unit : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ ψ : DirichletCharacter ℂ q, ∀ M : ℝ, ∀ᶠ x : ℝ in Filter.atTop, ∀ α : ℝ,
    1 ≤ |α| → |α| ≤ x → M < charDistSq x (fun _ => 1) ψ α

end

end GelfondSarnak.MorphicInputs
