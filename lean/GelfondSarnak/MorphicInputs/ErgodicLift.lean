import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Metrizable.Basic

/-!
# Lifting ergodic measures through topological factor maps

Appendix E works on the decorated two-sided slot subshift `X` and transfers its
conclusions to `X_w`, which is a topological factor of it ("The letter map from slots to
the original output recovers `w`"; "Every one-sided point of `X_w` lifts to the one-sided
decorated closure by compactness"). The transfer of statements about ergodic measures
uses the following standard fact, proved in `MorphicInputs/ErgodicLiftProof.lean`.

Standard proof: for a continuous surjection `π : Y → X` of compact metrizable spaces the
push-forward `π_*` maps the probability measures on `Y` onto those on `X`; Cesàro averages
of `S`-translates of a preimage of an invariant `μ` have invariant weak* limit points, so
the fibre `{ν invariant : π_* ν = μ}` is a nonempty, convex, weak* compact set. By
Krein–Milman it has an extreme point, and when `μ` is ergodic every extreme point of the
fibre is extreme among all invariant probabilities, hence ergodic.

Sources: P. Walters, *An Introduction to Ergodic Theory*, GTM 79, Springer 1982, §6.1
(weak* compactness of `M(X)`, `M(X,T)`; ergodic measures are the extreme points,
Thm. 6.10); the fibre statement over an ergodic measure, e.g. M. Einsiedler, T. Ward,
*Ergodic Theory with a view towards Number Theory*, GTM 259, §4.2 and §6.1, and, in exactly
this form (fibre compact and convex, extreme points ergodic), the lemma on measure fibres in
arXiv:2408.14981 (Lemma 1.6).
-/

set_option autoImplicit false

namespace GelfondSarnak.MorphicInputs

open MeasureTheory

/-- Statement, proved as `ergodicLift_holds` in `MorphicInputs/ErgodicLiftProof.lean`
(lifting ergodic measures through topological factors; sources in the module docstring). Let
`π : Y → X` be a continuous surjection of compact metrizable spaces with `π ∘ S = T ∘ π` for
continuous `S`, `T`. Every ergodic `T`-invariant probability on `X` is the image of an
ergodic `S`-invariant probability on `Y`. -/
def ErgodicLift : Prop :=
  ∀ (Y X : Type) [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (S : Y → Y) (T : X → X) (π : Y → X), Continuous S → Continuous T → Continuous π →
    Function.Surjective π → (∀ y, π (S y) = T (π y)) →
    ∀ μ : Measure X, IsProbabilityMeasure μ → Ergodic T μ →
      ∃ ν : Measure Y, IsProbabilityMeasure ν ∧ Ergodic S ν ∧ ν.map π = μ

end GelfondSarnak.MorphicInputs
