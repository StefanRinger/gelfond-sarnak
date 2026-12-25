import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Birkhoff's pointwise ergodic theorem (standard statement)

Mathlib has von Neumann's mean ergodic theorem (`Mathlib.Analysis.InnerProductSpace.MeanErgodic`)
but not Birkhoff's pointwise ergodic theorem. The proof of (d:geometric-pair-bound)
("Under `τ`, the ergodic theorem makes `a_n = F(T^{Dpn}x) conj G(T^{Dqn}y)` have a limiting mean
`Z(x,y)`") uses it for a bounded measurable function on a probability space. It is stated here
as a proposition, and `BirkhoffProof.lean` proves it (`birkhoffPointwise_holds`).

Sources: G. D. Birkhoff, *Proof of the ergodic theorem*, Proc. Natl. Acad. Sci. USA 17 (1931),
656–660; M. Einsiedler, T. Ward, *Ergodic Theory with a view towards Number Theory*, GTM 259,
Springer 2011, Theorem 2.30; P. Walters, *An Introduction to Ergodic Theory*, GTM 79,
Springer 1982, Theorem 1.14 (for integrable functions; here only bounded measurable ones).
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace GelfondSarnak.MorphicInputs

/-- Statement, proved as `birkhoffPointwise_holds` in `MorphicInputs/BirkhoffProof.lean`
(Birkhoff's pointwise ergodic theorem, bounded case; sources in the module docstring). For a
measure-preserving map `S` of a probability space and a bounded measurable `f`, the averages
`N⁻¹ ∑_{n<N} f(S^n z)` converge almost everywhere to a measurable function. -/
def BirkhoffPointwise : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (τ : Measure Ω) [IsProbabilityMeasure τ] (S : Ω → Ω),
    MeasurePreserving S τ τ → ∀ f : Ω → ℂ, Measurable f → (∃ M : ℝ, ∀ z, ‖f z‖ ≤ M) →
    ∃ Z : Ω → ℂ, Measurable Z ∧ ∀ᵐ z ∂τ,
      Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, f (S^[n] z)) atTop (𝓝 (Z z))

end GelfondSarnak.MorphicInputs
