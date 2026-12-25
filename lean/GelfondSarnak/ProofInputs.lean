import GelfondSarnak.Targets.Main
import GelfondSarnak.Targets.Global
import GelfondSarnak.Targets.Local

/-!
# Statements used as explicit hypotheses

The propositions below are explicit parameters of intermediate theorems. All of them are proved
in the library:

* `GlobalDigitalEstimate` (the digital estimate `b:digital-estimate` for a fixed input):
  `PowerTransfer.allInputs_globalDigitalEstimate` in `Power/PowerGlobalConclusion.lean`;
* `UniformPolynomialDigitalEstimate` (the digital estimate, uniform in the coefficients of polynomials):
  `Transfer.polynomial_uniformDigitalEstimate` in `Transfer/PolynomialGlobalConclusion.lean`;
* `PrimeNumberTheoremInProgressions` and `MobiusCancellationInProgressions`:
  `Unconditional.primeNumberTheoremInProgressions` and
  `Unconditional.mobiusCancellationInProgressions` in `Unconditional/GRHProved.lean`.

The local window theorem `b:local-window` is proved in `Local/LocalWindowTheorem.lean`, and the main word theorem is derived from
`GlobalDigitalEstimate` in `Targets/MainFromGlobal.lean`. The two statements on progressions are
used only by the limit theorems for automatic sequences.
-/

set_option autoImplicit false

namespace GelfondSarnak

namespace ProofInputs

open scoped BigOperators
open Classical

/-- Paper: b:digital-estimate, for every admissible input. Proved as
`PowerTransfer.allInputs_globalDigitalEstimate` in `Power/PowerGlobalConclusion.lean`. -/
def GlobalDigitalEstimate : Prop :=
  ∀ (data : Targets.GlobalData) (input : Targets.AdmissibleInput),
    Targets.GlobalConclusion data input

/-- Paper: b:glob-coefficient-uniformity, the coefficient-uniform estimate for polynomials.
Proved as `polynomial_uniformDigitalEstimate` in `Transfer/PolynomialGlobalConclusion.lean`.
-/
def UniformPolynomialDigitalEstimate : Prop :=
  ∀ (data : Targets.GlobalData) (degree : ℕ), 2 ≤ degree →
    ∀ leadingLower coefficientPower : ℝ, 0 < leadingLower → 0 < coefficientPower →
      Targets.CoefficientUniformConclusion data degree leadingLower coefficientPower

/-- The prime number theorem in every fixed progression, including the zero limit for nonunit
residue classes. Source: T. Tao, Lecture notes on the primes, Numbers in the Universe, p. 3,
equation (1.5), bibliography key `taoPNT`. The ordinary prime number theorem and the asymptotic
count of primes are consequences. Proved as `Unconditional.primeNumberTheoremInProgressions` in
`Unconditional/GRHProved.lean`. -/
def PrimeNumberTheoremInProgressions : Prop :=
  ∀ R : ℕ, 1 ≤ R → ∀ r : ZMod R,
    Filter.Tendsto
      (fun N : ℕ => (N : ℝ)⁻¹ *
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod R) = r),
          ArithmeticFunction.vonMangoldt n)
      Filter.atTop
      (nhds (if IsUnit r then (Nat.totient R : ℝ)⁻¹ else 0))

/-- Möbius cancellation on every fixed residue class, with no modulus-uniform rate asserted.
Source: C. Muellner, Automatic sequences fulfill the Sarnak conjecture, Theorem 1.2, applied to
the periodic residue indicator, bibliography key `muellner2017`. It is used for the structured
part of the automatic sequences and says nothing about polynomial sampling. Proved as
`Unconditional.mobiusCancellationInProgressions` in `Unconditional/GRHProved.lean`. Uniform bounds
for intervals with varying endpoints must be derived separately from these fixed-modulus
partial-sum limits. -/
def MobiusCancellationInProgressions : Prop :=
  ∀ R : ℕ, 1 ≤ R → ∀ r : ZMod R,
    Filter.Tendsto
      (fun N : ℕ => (N : ℝ)⁻¹ *
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod R) = r),
          (ArithmeticFunction.moebius n : ℝ))
      Filter.atTop (nhds 0)

end ProofInputs

end GelfondSarnak
