import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-!
# OpenAI FormalConjectures GRH statement interface (without importing OAI)

The definition `trivialZeros` is taken verbatim from `openai/math`,
`lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean`
(commit `0a7d702ba75db81ba09de7600adeefcd637588c1`, Apache License 2.0,
Copyright 2026 The Formal Conjectures Authors).

`PrimitiveDirichletGRH` states the exact proposition proved by
`OAI.NumberTheory.GRH.generalized_riemann_hypothesis` (lines 179–182 of
`FormalConjectures.lean`), without importing any file from `openai/math`.
-/

set_option autoImplicit false
noncomputable section
open Classical

namespace GelfondSarnak.Unconditional

open DirichletCharacter

/-- Let `χ` be a Dirichlet character, `trivialZeros` is the set of trivial zeros of the
Dirichlet L-function of `χ` which is always a set of non-positive integers.
- `χ = 1` then the Dirichlet L-function is the Riemann zeta function, having trivial
  zeroes at all negative even integers (exclude `0`).
- `χ` is odd, then the trivial zeroes are the negative odd integers.
- `χ ≠ 1` is even, then the trivial zeroes are the non-positive even integers.

Copied verbatim from `openai/math` (`FormalConjectures.lean`, Apache-2.0). -/
def trivialZeros {q : ℕ} (χ : DirichletCharacter ℂ q) : Set ℤ :=
  if q = 1 then {-2 * (n + 1) | (n : ℕ) } else
    if χ.Odd then { -2 * n - 1 | (n : ℕ) } else
      { - 2 * n | (n : ℕ) }

/-- Exact type of `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` from
`openai/math` (`FormalConjectures.lean`, lines 179–182): all non-trivial zeros
of the Dirichlet L-function of every primitive Dirichlet character have real part `1 / 2`. -/
def PrimitiveDirichletGRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → ∀ (s : ℂ), χ.LFunction s = 0 →
      s ∉ Int.cast '' trivialZeros χ → s.re = 1 / 2

end GelfondSarnak.Unconditional
