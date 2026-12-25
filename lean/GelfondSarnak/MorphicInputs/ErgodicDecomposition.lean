import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Ergodic decomposition with finitely many ergodic measures

Mathlib has no ergodic decomposition. The proofs of `d:ac-transfer`, `d:multiples-marginal`
and `d:density-power` write an invariant probability `ν` as `∑ a_i ν_i` over the finite
ergodic list and choose disjoint invariant Borel sets `X_i` with `ν_i(X_i) = 1`
(Appendix E, proof of d:ac-transfer: "Write `ν = ∑_i a_i ν_i` for the finite ergodic list.
Choose disjoint invariant Borel sets `X_i` of generic points …"). This is the following
standard fact, stated here as a proposition. `ErgodicDecompositionProof.lean` proves it
(`finiteErgodicDecompositionStd_holds`).

Sources:
* Ergodic decomposition of an invariant probability of a measurable map on a standard
  Borel space: M. Einsiedler, T. Ward, *Ergodic Theory with a view towards Number Theory*,
  GTM 259, Springer 2011, §4.2 (Ergodic decomposition) and §6.1 (The ergodic theorem and
  decomposition revisited); M. Viana, K. Oliveira, *Foundations of Ergodic Theory*,
  Cambridge 2016, Ch. 5 (Ergodic decomposition).
* Distinct ergodic invariant probabilities are mutually singular, and are carried by
  disjoint invariant sets: P. Walters, *An Introduction to Ergodic Theory*, Springer 1982,
  Thm. 6.10 (iv); strictly invariant carriers are `⋃_N ⋂_{n ≥ N} T^{-n} C`.
-/

set_option autoImplicit false

namespace GelfondSarnak.MorphicInputs

open MeasureTheory
open scoped ENNReal

/-- Statement, proved as `finiteErgodicDecompositionStd_holds` in
`MorphicInputs/ErgodicDecompositionProof.lean` (ergodic decomposition with finitely many
ergodic components; sources in the module docstring). Let `T` be a measurable map of a
standard Borel space and `Y` a measurable `T`-invariant set such that only finitely many
ergodic invariant probabilities live on `Y`. Then every invariant probability `ν` on `Y`
splits along finitely many disjoint, strictly invariant measurable sets `A_i` of positive
mass, `ν` is carried by their union, and each normalized restriction `ν(A_i)⁻¹ ν|_{A_i}` is
ergodic. -/
def FiniteErgodicDecompositionStd : Prop :=
  ∀ (Z : Type) [MeasurableSpace Z] [StandardBorelSpace Z] (T : Z → Z), Measurable T →
    ∀ (Y : Set Z), MeasurableSet Y → T ⁻¹' Y = Y →
    (∃ S : Set (Measure Z), S.Finite ∧
      ∀ μ : Measure Z, IsProbabilityMeasure μ → Ergodic T μ → μ Y = 1 → μ ∈ S) →
    ∀ (ν : Measure Z) [IsProbabilityMeasure ν], MeasurePreserving T ν ν → ν Yᶜ = 0 →
    ∃ (k : ℕ) (A : Fin k → Set Z), (∀ i, MeasurableSet (A i)) ∧ (∀ i, T ⁻¹' A i = A i) ∧
      Pairwise (fun i i' => Disjoint (A i) (A i')) ∧ ν (⋃ i, A i)ᶜ = 0 ∧
      ∀ i, 0 < ν (A i) ∧ Ergodic T ((ν (A i))⁻¹ • ν.restrict (A i))

end GelfondSarnak.MorphicInputs
