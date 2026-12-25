module

public import GelfondSarnak.Inverse.Parameters
public import Mathlib.Algebra.Polynomial.Degree.Defs

@[expose] public section

/-! # The induction predicate for the simultaneous inverse estimate -/

set_option autoImplicit false

namespace GelfondSarnak

/-- Paper: a:weyl-inverse. The full degree-indexed claim in the reciprocal density parameter
`T=delta⁻¹`. -/
def InverseEstimate (d : ℕ) : Prop :=
  ∀ (T Y eta : ℝ), 8 ≤ T → T ^ inverseExponent d ≤ Y →
    0 ≤ eta → eta ≤ (T ^ inverseExponent d)⁻¹ →
    ∀ (P : Polynomial ℝ), P.natDegree ≤ d →
    ∀ (A : Finset ℤ), Y / T ≤ A.card →
      (∀ n ∈ A, 0 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y) →
      (∀ n ∈ A, circleNorm (P.eval (n : ℝ)) ≤ eta) →
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ T ^ inverseExponent d ∧
        ∀ i ≤ d, circleNorm ((q : ℝ) * P.coeff i) ≤ eta * T ^ inverseExponent d / Y ^ i

end GelfondSarnak
