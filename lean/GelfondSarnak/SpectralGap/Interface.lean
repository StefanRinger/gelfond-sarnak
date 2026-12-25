import GelfondSarnak.Spectral.Statements
import GelfondSarnak.Spectral.AdditiveCocycle
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.Polynomial.Roots

/-!
# Theorem E: intermediate statements of the proof

Definitions only. Every proposition below is an intermediate statement that is proved in this
directory; none of them is an assumption of the final theorems.

* `FiniteGap`: e:finite-gap, one strict normalized first moment.
* `PeriodTest`: e:test, the finite periodic test.
* `LineSubproducts`: e:generic-subproducts, simultaneous subproduct bounds on a length line.
* `TorusProducts`: exponential large-deviation form of e:pisot on the full torus.
* `SubstitutionSpectralConclusion`: e:pisot, eq:main-binary-line, eq:main-word-exception, eq:main-word-moment and
  e:carrier for a substitution on `d` letters.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory
open scoped BigOperators Matrix

variable {d : ℕ}

/-- The incidence matrix over `ℚ`. -/
def rationalIncidence (σ : Substitution (Fin d)) : Matrix (Fin d) (Fin d) ℚ :=
  (incidenceMatrix σ).map (Nat.cast : ℕ → ℚ)

/-- The incidence matrix over `ℂ`. -/
def complexIncidence (σ : Substitution (Fin d)) : Matrix (Fin d) (Fin d) ℂ :=
  (incidenceMatrix σ).map (Nat.cast : ℕ → ℂ)

/-- Irreducibility over `ℚ` of the incidence polynomial. -/
def IrreducibleIncidence (σ : Substitution (Fin d)) : Prop :=
  Irreducible (rationalIncidence σ).charpoly

/-- The distinct complex eigenvalues of the incidence matrix. -/
def incidenceRoots (σ : Substitution (Fin d)) : Finset ℂ :=
  (complexIncidence σ).charpoly.roots.toFinset

/-- No incidence eigenvalue has modulus one. -/
def HyperbolicIncidence (σ : Substitution (Fin d)) : Prop :=
  ∀ α ∈ incidenceRoots σ, ‖α‖ ≠ 1

/-- The Perron value is Pisot: every other incidence eigenvalue lies inside the unit disc. -/
def PisotIncidence (σ : Substitution (Fin d)) (θ : ℝ) : Prop :=
  ∀ α ∈ incidenceRoots σ, α ≠ (θ : ℂ) → ‖α‖ < 1

/-- The contraction factor of an eigenvalue: `|α|` if stable, `|α|⁻¹` if unstable. -/
def conjFactor (α : ℂ) : ℝ := min ‖α‖ ‖α‖⁻¹

/-- Paper: e:test. The finite periodic test at the point `z` with period `q`. -/
def PeriodTest (σ : Substitution (Fin d)) (θ : ℝ) (q : ℕ)
    (z : Fin d → FrequencyCircle) : Prop :=
  ∀ ν ∈ spectrum ℂ (additiveFourierProduct σ q z), ∀ m : ℂ → ℕ,
    ‖ν‖ * ∏ α ∈ incidenceRoots σ, conjFactor α ^ (q * m α) ≠ θ ^ ((q : ℝ) / 2)

/-- Paper: e:finite-gap. -/
def FiniteGap (σ : Substitution (Fin d)) (θ : ℝ) : Prop :=
  ∃ h : ℕ, 1 ≤ h ∧
    (∫ z, frobeniusNorm (additiveFourierProduct σ h z) ∂letterTorusHaar d) < θ ^ ((h : ℝ) / 2)

/-- Exponential large-deviation form of the full-torus estimate. -/
def TorusProducts (σ : Substitution (Fin d)) (θ : ℝ) : Prop :=
  ∃ C c ω : ℝ, 0 < C ∧ 0 < c ∧ ω < Real.log θ / 2 ∧ ∀ n : ℕ, 1 ≤ n →
    ∃ E : Set (Fin d → FrequencyCircle), MeasurableSet E ∧
      letterTorusHaar d E ≤ ENNReal.ofReal (C * Real.exp (-c * n)) ∧
      ∀ z ∉ E, frobeniusNorm (additiveFourierProduct σ n z) ≤ C * Real.exp (ω * n)

/-- Paper: e:generic-subproducts. Simultaneous subproduct bounds on the line `z = t u`. -/
def LineSubproducts (σ : Substitution (Fin d)) (θ : ℝ) (u : Fin d → ℕ) : Prop :=
  ∃ C c a ω : ℝ, 0 < C ∧ 0 < c ∧ 0 ≤ a ∧ 0 < ω ∧ a + ω < Real.log θ / 2 ∧
    ∀ K : ℕ, 1 ≤ K → ∃ E : Set FrequencyCircle, MeasurableSet E ∧
      circleHaar E ≤ ENNReal.ofReal (C * Real.exp (-c * K)) ∧
      ∀ t ∉ E, ∀ i m : ℕ, i + m ≤ K →
        frobeniusNorm (additiveFourierProduct σ m
            ((incidenceTorusAction σ)^[i] (fun k => u k • t))) ≤
          C * Real.exp (a * K) * Real.exp (ω * m)

/-- Paper: e:pisot and e:binary, analytic, word and carrier conclusions on `d` letters. For
`d = 2` this is `BinarySpectralConclusion`. -/
structure SubstitutionSpectralConclusion (σ : Substitution (Fin d)) (θ : ℝ) : Prop where
  torus : ∃ (C ε : ℝ), 0 ≤ C ∧ 0 < ε ∧
    (∀ n : ℕ, 1 ≤ n →
      Integrable (fun z => frobeniusNorm (additiveFourierProduct σ n z))
        (letterTorusHaar d) ∧
      (∫ z, frobeniusNorm (additiveFourierProduct σ n z) ∂letterTorusHaar d) ≤
        C * θ ^ ((n : ℝ) / 2) * Real.exp (-ε * n)) ∧
    (∀ᵐ z ∂letterTorusHaar d,
      ExpGrowth.expGrowthSup (fun n =>
        ENNReal.ofReal (euclideanOperatorNorm (additiveFourierProduct σ n z))) ≤
          ((Real.log θ / 2 - ε : ℝ) : EReal))
  line : ∀ u : Fin d → ℕ, (∀ i, 0 < u i) →
    ∃ (C ε : ℝ), 0 ≤ C ∧ 0 < ε ∧
      (∀ n : ℕ, 1 ≤ n →
        Integrable (fun t =>
          frobeniusNorm (additiveFourierProduct σ n (fun i => u i • t))) circleHaar ∧
        (∫ t, frobeniusNorm (additiveFourierProduct σ n (fun i => u i • t))
          ∂circleHaar) ≤ C * θ ^ ((n : ℝ) / 2) * Real.exp (-ε * n)) ∧
      (∀ᵐ t ∂circleHaar,
        ExpGrowth.expGrowthSup (fun n => ENNReal.ofReal
          (euclideanOperatorNorm (additiveFourierProduct σ n (fun i => u i • t)))) ≤
            ((Real.log θ / 2 - ε : ℝ) : EReal))
  words : ∀ (b : ℕ) (π : WordOutput d b), NontrivialOutput π →
    Nonempty (WordSpectralConclusion σ θ π)

end GelfondSarnak.Spectral
