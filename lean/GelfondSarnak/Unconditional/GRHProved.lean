import GelfondSarnak.Vendor.OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures
import GelfondSarnak.Unconditional.GRHBridge
import GelfondSarnak.Unconditional.ProgressionsFromGRH

/-!
# Dirichlet GRH as a theorem (from `openai/math`)

`OAI.NumberTheory.GRH.generalized_riemann_hypothesis` (`openai/math`, merge commit
`0a7d702ba75db81ba09de7600adeefcd637588c1`, file
`OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean`, vendored under
`GelfondSarnak/Vendor/OAI/`, origin in `Vendor/OAI/NOTICE.md`) proves the Riemann hypothesis for
the Dirichlet `L`-functions of primitive characters. With the bridge
`grhDirichlet_of_primitive` it gives `GRHDirichlet`, the form used by `LambertDigits` and the
paper, and with it the two statements on arithmetic progressions in `GelfondSarnak.ProofInputs`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Unconditional

/-- Dirichlet GRH for primitive characters, from `openai/math`. -/
theorem primitiveDirichletGRH : PrimitiveDirichletGRH := by
  intro q _ χ hχ s hs hnt
  exact OAI.NumberTheory.GRH.generalized_riemann_hypothesis q χ hχ s hs
    (by simpa only [trivialZeros, OAI.NumberTheory.GRH.trivialZeros] using hnt)

/-- Dirichlet GRH in the form `LambertDigits.PrimeInputs.Transcendence.GRHDirichlet`. -/
theorem grhDirichlet : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet :=
  grhDirichlet_of_primitive primitiveDirichletGRH

/-- The prime number theorem in every fixed progression. -/
theorem primeNumberTheoremInProgressions :
    GelfondSarnak.ProofInputs.PrimeNumberTheoremInProgressions :=
  primeNumberTheoremInProgressions_of_GRH grhDirichlet

/-- Möbius cancellation in every fixed progression. -/
theorem mobiusCancellationInProgressions :
    GelfondSarnak.ProofInputs.MobiusCancellationInProgressions :=
  mobiusCancellationInProgressions_of_GRH grhDirichlet

end GelfondSarnak.Unconditional
