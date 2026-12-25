import GelfondSarnak.Morphic.Statements
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Short means and twisted means of multiplicative functions, definitions

Paper, proof of Lemma d:short-projected ("First treat frequency zero"): "On every band `[X,2X)`
with `X = c'N_j`, apply [MR, Theorem 1.7] to `f_j = a_jb`, `ρ = 1/20`, `h = H`, and
`δ = (log H)^{−1/2}`. … If `|t| ≥ 1`, the second factor tends to zero. Otherwise a nonvanishing
twisted mean up to either `X` or `2X`, by the Halász theorem [Halasz, p. 2, (1.2)], gives bounded
distance of `f_j` to `n^{i(t+v)}` for some `|v| ≤ log(2X)`."

This file defines the three quantities in [MR, Definition 1.6 and Theorem 1.7]
(arXiv:2007.04290v1): the distance sum `∑_{p≤X} (1 − Re f(p)p^{−it})/p`, the factor
`h⁻¹ ∫_x^{x+h} u^{it} du` and the twisted mean `X⁻¹ ∑_{X<n≤2X} f(n)n^{−it}`, with
`u^{it} = exp(it log u)` and `n^{−it} = exp(−it log n)`. The case of the theorem that the paper uses
is `Morphic.mrPretentiousNear_holds` (`Morphic/MRPretAssembly.lean`). Halász's theorem is used in
the form `halasz_general_mean_value` of `LambertDigits`.
-/

set_option autoImplicit false

namespace GelfondSarnak.MorphicInputs

noncomputable section

open Real

/-- `∑_{p ≤ X} (1 − Re f(p)p^{−it})/p` (MR (10), GS (1.2); the same sum as
`Morphic.pretDistSq`). -/
def mrDistSq (X : ℝ) (f : ℕ → ℂ) (t : ℝ) : ℝ :=
  ∑ p ∈ (Finset.range (⌊X⌋₊ + 1)).filter Nat.Prime,
    (1 - (f p * Complex.exp (((-(t * Real.log p)) : ℝ) * Complex.I)).re) / p

/-- `h⁻¹ ∫_x^{x+h} u^{it} du`. -/
def mrIntegralFactor (x h t : ℝ) : ℂ :=
  (h : ℂ)⁻¹ * ∫ v in x..(x + h), Complex.exp (((t * Real.log v : ℝ) : ℂ) * Complex.I)

/-- `X⁻¹ ∑_{X<n≤2X} f(n)n^{−it}`. -/
def mrMean (f : ℕ → ℂ) (X t : ℝ) : ℂ :=
  (X : ℂ)⁻¹ * ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
    f n * Complex.exp (((-(t * Real.log n)) : ℝ) * Complex.I)

end

end GelfondSarnak.MorphicInputs
