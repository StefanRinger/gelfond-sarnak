import GelfondSarnak.Effective.Defs
import GelfondSarnak.SpectralGap.MasterE

/-!
# Effective savings: intermediate statements

Paper: e:effective. Definitions only. Every proposition below is an intermediate statement that
is proved in this directory; none of them is an assumption of the final theorem.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory
open scoped BigOperators Matrix

variable {d : ℕ}

/-- Paper: e:effective. Simultaneous bounds of all matrix subproducts along the orbit of a base,
with explicit constants. This is `LineSubproducts` and `TorusProducts` with the constants as
parameters. -/
def EffProducts {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (pt : X → Fin d → FrequencyCircle) (σ : Substitution (Fin d)) (θ C c γ : ℝ) : Prop :=
  0 < C ∧ 0 < c ∧ 0 < γ ∧ γ ≤ Real.log θ / 4 ∧
    ∀ K : ℕ, 1 ≤ K → ∃ E : Set X, MeasurableSet E ∧
      μ E ≤ ENNReal.ofReal (C * Real.exp (-c * K)) ∧
      ∀ x ∉ E, ∀ i m : ℕ, i + m ≤ K →
        frobeniusNorm (additiveFourierProduct σ m ((incidenceTorusAction σ)^[i] (pt x))) ≤
          C * Real.exp (γ / 2 * K) * Real.exp ((Real.log θ / 2 - γ) * m)

/-- The products on a base of the certificate. -/
def EffBase.Products (σ : Substitution (Fin d)) (θ C c γ : ℝ) : EffBase d → Prop
  | .torus => EffProducts (letterTorusHaar d) id σ θ C c γ
  | .line u => EffProducts circleHaar (fun (t : FrequencyCircle) i => u i • t) σ θ C c γ

/-- Paper: e:pisot and eq:main-binary-line with explicit constants, in the exact form of
`SubstitutionSpectralConclusion`: first moments and the almost sure upper exponent on a base. -/
def EffBase.MomentBound (σ : Substitution (Fin d)) (θ C ε : ℝ) : EffBase d → Prop
  | .torus => 0 ≤ C ∧ 0 < ε ∧
      (∀ n : ℕ, 1 ≤ n →
        Integrable (fun z => frobeniusNorm (additiveFourierProduct σ n z)) (letterTorusHaar d) ∧
        (∫ z, frobeniusNorm (additiveFourierProduct σ n z) ∂letterTorusHaar d) ≤
          C * θ ^ ((n : ℝ) / 2) * Real.exp (-ε * n)) ∧
      (∀ᵐ z ∂letterTorusHaar d,
        ExpGrowth.expGrowthSup (fun n =>
          ENNReal.ofReal (euclideanOperatorNorm (additiveFourierProduct σ n z))) ≤
            ((Real.log θ / 2 - ε : ℝ) : EReal))
  | .line u => 0 ≤ C ∧ 0 < ε ∧
      (∀ n : ℕ, 1 ≤ n →
        Integrable (fun t =>
          frobeniusNorm (additiveFourierProduct σ n (fun i => u i • t))) circleHaar ∧
        (∫ t, frobeniusNorm (additiveFourierProduct σ n (fun i => u i • t)) ∂circleHaar) ≤
          C * θ ^ ((n : ℝ) / 2) * Real.exp (-ε * n)) ∧
      (∀ᵐ t ∂circleHaar,
        ExpGrowth.expGrowthSup (fun n => ENNReal.ofReal
          (euclideanOperatorNorm (additiveFourierProduct σ n (fun i => u i • t)))) ≤
            ((Real.log θ / 2 - ε : ℝ) : EReal))

/-- Paper: eq:main-word-exception, eq:main-word-moment and e:carrier with the rational data `w`. The full conclusion
`WordSpectralConclusion` holds with the savings, the exceptional constant and the width constants
of `w`, and `w.moment s₀ l` is a moment constant for all real orders `0 < s ≤ s₀ < 2`. -/
def EffWordBound {b : ℕ} (σ : Substitution (Fin d)) (θ : ℝ) (π : WordOutput d b)
    (w : EffWord) : Prop :=
  ∃ W : WordSpectralConclusion σ θ π, W.epsilon = w.epsilon ∧ W.delta = w.delta ∧
    W.exceptionalConstant = w.exceptional ∧ (∀ l, W.widthConstant l = w.width l) ∧
    ∀ (s₀ : ℚ), s₀ < 2 → ∀ s : ℝ, 0 < s → s ≤ s₀ → ∀ l : ℕ, 1 ≤ l →
      (0 : ℝ) ≤ w.moment s₀ l ∧ ∀ H : ℕ, 2 ≤ H →
        (∫ t, (maximalWordSumTwo σ π H l t) ^ s ∂circleHaar) ≤
          w.moment s₀ l * (H : ℝ) ^ (s / 2 - maximalMomentSaving w.epsilon w.delta s) ∧
        (∫ t, (maximalWordSumOne σ π H l t) ^ s ∂circleHaar) ≤
          w.moment s₀ l * (H : ℝ) ^ (s / 2 - maximalMomentSaving w.epsilon w.delta s)

/-- The part of a term `Re (c e(k z))` of the majorant which does not average out. -/
def effMeanPart (κ : EffKind) (c : ℂ) (k : Fin d → ℤ) (z : Fin d → FrequencyCircle) : ℝ :=
  match κ with
  | .free => (c * torusPhase k z).re
  | .zero _ => c.re
  | _ => 0

/-- Paper: e:effective. What the termination proof extracts from the qualitative theorems: a
level `h` and a classification of all frequencies which is eventually verified by the integer
test, such that every trigonometric polynomial close to `θ^{-h/2} ‖B_h‖_F` from below has a
nonaveraging part strictly below one. -/
def EffGapData (σ : Substitution (Fin d)) (θ : ℝ) (base : EffBase d) : Prop :=
  ∃ (h : ℕ) (ρ : ℝ) (kind : (Fin d → ℤ) → EffKind), 1 ≤ h ∧ ρ < 1 ∧
    (∀ k, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ G₀ : ℕ, ∀ G ≥ G₀, effKindOK σ base n G k (kind k) = true) ∧
    ∀ (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) (δ : ℝ),
      (∀ z, ∑ k ∈ S, (c k * torusPhase k z).re ≤
        θ ^ (-((h : ℝ) / 2)) * frobeniusNorm (additiveFourierProduct σ h z) + δ) →
      ∀ z, ∑ k ∈ S, effMeanPart (kind k) (c k) k z ≤ ρ + δ

/-- Paper: e:effective. The two classes of substitutions: irreducible Pisot incidence, or two
letters. -/
def EffClass (σ : Substitution (Fin d)) (θ : ℝ) : Prop :=
  (IrreducibleIncidence σ ∧ PisotIncidence σ θ) ∨ d = 2

end GelfondSarnak.Spectral
