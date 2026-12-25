import GelfondSarnak.Spectral.FourierAlgebra
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Asymptotics.ExpGrowth
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Data.List.Infix

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal Matrix

/-- Paper: e:conventions. The additive circle has period one. -/
abbrev FrequencyCircle := AddCircle (1 : ℝ)

/-- Paper: e:conventions. Normalized Haar probability on the frequency circle. -/
def circleHaar : Measure FrequencyCircle :=
  @AddCircle.haarAddCircle (1 : ℝ) ⟨zero_lt_one⟩

/-- Paper: e:conventions. Product Haar probability on the full letter torus. -/
def letterTorusHaar (d : ℕ) : Measure (Fin d → FrequencyCircle) :=
  Measure.pi (fun _ : Fin d => circleHaar)

/-- Paper: eq:main-cocycle. This is the actual Fourier matrix
of the iterated word substitution, with the positive exponential convention. -/
def additiveFourierProduct {d : ℕ} (σ : Substitution (Fin d))
    (n : ℕ) (z : Fin d → FrequencyCircle) : Matrix (Fin d) (Fin d) ℂ :=
  fourierMatrix (iterateSubstitution σ n) (fun i => fourier 1 (z i))

/-- Paper: e:conventions. The unnormalized Frobenius norm. -/
def frobeniusNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, ‖M i j‖ ^ 2)

/-- Paper: e:conventions. The Euclidean operator norm, specified on the unit
sphere rather than using the default pointwise norm of a matrix type. -/
def euclideanOperatorNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  sSup {r | ∃ v : Fin d → ℂ, (∑ i, ‖v i‖ ^ 2) = 1 ∧
    r = Real.sqrt (∑ i, ‖(M *ᵥ v) i‖ ^ 2)}

/-- Paper: e:conventions. A positive Perron eigenvector fixes the Perron
value without identifying unrelated full-torus and line exponents. -/
def IsPositivePerronValue {d : ℕ} (σ : Substitution (Fin d)) (θ : ℝ) : Prop :=
  1 < θ ∧ ∃ v : Fin d → ℝ, (∀ i, 0 < v i) ∧
    (fun i j => (incidenceMatrix σ i j : ℝ)) *ᵥ v = θ • v

/-- Paper: e:conventions. The output alphabet is the canonical finite alphabet. -/
abbrev WordOutput (d b : ℕ) := Fin d → List (Fin b)

/-- Paper: e:conventions. Empty letter images are allowed, but not every image
may be empty. -/
def NontrivialOutput {d b : ℕ} (π : WordOutput d b) : Prop := ∃ i, π i ≠ []

/-- Paper: e:conventions. Actual output words, including erasing outputs. -/
def outputWord {d b : ℕ} (σ : Substitution (Fin d)) (π : WordOutput d b)
    (n : ℕ) (i : Fin d) : List (Fin b) :=
  (iterateSubstitution σ n i).flatMap π

/-- Paper: e:conventions. The factor language of the actual output iterates. -/
def outputLanguage {d b : ℕ} (σ : Substitution (Fin d)) (π : WordOutput d b) :
    Set (List (Fin b)) :=
  {w | ∃ n i, w.IsInfix (outputWord σ π n i)}

/-- Paper: e:conventions. The two-sided output subshift is defined by its factors. -/
def outputSpaceTwo {d b : ℕ} (σ : Substitution (Fin d)) (π : WordOutput d b) :
    Set (ℤ → Fin b) :=
  {x | ∀ (a : ℤ) (l : ℕ),
    List.ofFn (fun j : Fin l => x (a + (j.val : ℤ))) ∈ outputLanguage σ π}

/-- Paper: e:conventions. The one-sided output subshift uses the same language. -/
def outputSpaceOne {d b : ℕ} (σ : Substitution (Fin d)) (π : WordOutput d b) :
    Set (ℕ → Fin b) :=
  {x | ∀ (a l : ℕ),
    List.ofFn (fun j : Fin l => x (a + j.val)) ∈ outputLanguage σ π}

/-- Paper: eq:main-word-exception. The two-sided shift. -/
def shiftTwo {b : ℕ} (x : ℤ → Fin b) : ℤ → Fin b := fun j => x (j + 1)

/-- Paper: eq:main-word-exception. The one-sided shift. -/
def shiftOne {b : ℕ} (x : ℕ → Fin b) : ℕ → Fin b := fun j => x (j + 1)

/-- Paper: eq:main-word-maximum. The actual cylinder Fourier sum on an interval. -/
def cylinderSumTwo {b : ℕ} (x : ℤ → Fin b) (a : ℤ) (H l : ℕ)
    (F : (Fin l → Fin b) → ℂ) (t : FrequencyCircle) : ℂ :=
  ∑ j ∈ Finset.range H,
    F (fun k => x (a + (j : ℤ) + (k.val : ℤ))) * fourier (a + (j : ℤ)) t

/-- Paper: eq:main-word-maximum. The one-sided cylinder sum retains its interval start. -/
def cylinderSumOne {b : ℕ} (x : ℕ → Fin b) (a H l : ℕ)
    (F : (Fin l → Fin b) → ℂ) (t : FrequencyCircle) : ℂ :=
  ∑ j ∈ Finset.range H,
    F (fun k => x (a + j + k.val)) * fourier ((a + j : ℕ) : ℤ) t

/-- Paper: eq:main-word-maximum. The table and point supremum is taken before
integration. This is the two-sided maximal function in the paper. -/
def maximalWordSumTwo {d b : ℕ} (σ : Substitution (Fin d)) (π : WordOutput d b)
    (H l : ℕ) (t : FrequencyCircle) : ℝ :=
  sSup {r | ∃ x ∈ outputSpaceTwo σ π, ∃ F : (Fin l → Fin b) → ℂ,
    (∀ w, ‖F w‖ ≤ 1) ∧ r = ‖cylinderSumTwo x 0 H l F t‖}

/-- Paper: eq:main-word-maximum. The corresponding maximal function for one-sided points. -/
def maximalWordSumOne {d b : ℕ} (σ : Substitution (Fin d)) (π : WordOutput d b)
    (H l : ℕ) (t : FrequencyCircle) : ℝ :=
  sSup {r | ∃ x ∈ outputSpaceOne σ π, ∃ F : (Fin l → Fin b) → ℂ,
    (∀ w, ‖F w‖ ≤ 1) ∧ r = ‖cylinderSumOne x 0 H l F t‖}

/-- Standard spectral-measure specification (Herglotz--Bochner): positive finite
measures represent all nonnegative correlation moments. These determine the
negative moments by conjugation. No existence theorem is postulated here. -/
def IsCorrelationSpectralMeasure {X : Type*} [MeasurableSpace X]
    (T : X → X) (μ : Measure X) (f : X → ℂ) (ν : Measure FrequencyCircle) : Prop :=
  IsFiniteMeasure ν ∧ ∀ n : ℕ,
    (∫ t, fourier (n : ℤ) t ∂ν) =
      ∫ x, f ((T^[n]) x) * conj (f x) ∂μ

/-- Paper: e:carrier. The same set carries every spectral measure for every
invariant probability supported on the specified subshift. Existence of the
spectral measures is included, preventing a vacuous carrier statement. -/
def IsCommonSpectralCarrier {X : Type*} [MeasurableSpace X]
    (S : Set X) (T : X → X) (D : Set FrequencyCircle) : Prop :=
  ∀ μ : Measure X, IsProbabilityMeasure μ → μ Sᶜ = 0 →
    MeasurePreserving T μ μ →
      (∀ f : X → ℂ, MemLp f 2 μ →
        ∃ ν : Measure FrequencyCircle, IsCorrelationSpectralMeasure T μ f ν) ∧
      (∀ (f : X → ℂ), MemLp f 2 μ → ∀ ν : Measure FrequencyCircle,
        IsCorrelationSpectralMeasure T μ f ν → ν Dᶜ = 0)

/-- Paper: e:binary and e:pisot. Pure singularity allows both atoms and
singular continuous components and covers every square-integrable observable. -/
def HasPurelySingularSpectrum {X : Type*} [MeasurableSpace X]
    (T : X → X) (μ : Measure X) : Prop :=
  ∀ f : X → ℂ, MemLp f 2 μ → ∃ ν : Measure FrequencyCircle,
    IsCorrelationSpectralMeasure T μ f ν ∧ ν.MutuallySingular circleHaar

/-- Paper: eq:main-word-moment. The precise saving stated in the paper. -/
def maximalMomentSaving (ε δ s : ℝ) : ℝ :=
  (1 / 2) * min (s * ε) ((1 - s / 2) * δ)

/-- Paper: eq:main-word-exception, eq:main-word-moment and e:carrier. Constants and exceptional
sets are chosen before the cylinder width, point, table and interval start.
The two systems use the same output-dependent carrier and exceptional sets. -/
structure WordSpectralConclusion {d b : ℕ} (σ : Substitution (Fin d))
    (θ : ℝ) (π : WordOutput d b) where
  epsilon : ℝ
  delta : ℝ
  exceptionalConstant : ℝ
  widthConstant : ℕ → ℝ
  exceptionalSet : ℕ → Set FrequencyCircle
  epsilon_pos : 0 < epsilon
  delta_pos : 0 < delta
  delta_lt_one : delta < 1
  exceptionalConstant_nonneg : 0 ≤ exceptionalConstant
  widthConstant_nonneg : ∀ l, 0 ≤ widthConstant l
  maximal_continuous_two : ∀ H l, Continuous (maximalWordSumTwo σ π H l)
  maximal_continuous_one : ∀ H l, Continuous (maximalWordSumOne σ π H l)
  exceptional_measurable : ∀ H, MeasurableSet (exceptionalSet H)
  exceptional_bound : ∀ H : ℕ, 2 ≤ H →
    circleHaar (exceptionalSet H) ≤ ENNReal.ofReal
      (exceptionalConstant * (H : ℝ) ^ (-delta))
  maximal_bound_two : ∀ (H l : ℕ), 2 ≤ H → 1 ≤ l → ∀ t,
    t ∉ exceptionalSet H →
      maximalWordSumTwo σ π H l t ≤ widthConstant l * (H : ℝ) ^ (1 / 2 - epsilon)
  maximal_bound_one : ∀ (H l : ℕ), 2 ≤ H → 1 ≤ l → ∀ t,
    t ∉ exceptionalSet H →
      maximalWordSumOne σ π H l t ≤ widthConstant l * (H : ℝ) ^ (1 / 2 - epsilon)
  interval_bound_two : ∀ (H l : ℕ), 2 ≤ H → 1 ≤ l → ∀ t,
    t ∉ exceptionalSet H → ∀ x ∈ outputSpaceTwo σ π, ∀ (a : ℤ)
    (F : (Fin l → Fin b) → ℂ), (∀ w, ‖F w‖ ≤ 1) →
      ‖cylinderSumTwo x a H l F t‖ ≤ widthConstant l * (H : ℝ) ^ (1 / 2 - epsilon)
  interval_bound_one : ∀ (H l : ℕ), 2 ≤ H → 1 ≤ l → ∀ t,
    t ∉ exceptionalSet H → ∀ x ∈ outputSpaceOne σ π, ∀ (a : ℕ)
    (F : (Fin l → Fin b) → ℂ), (∀ w, ‖F w‖ ≤ 1) →
      ‖cylinderSumOne x a H l F t‖ ≤ widthConstant l * (H : ℝ) ^ (1 / 2 - epsilon)
  moments : ∀ (s : ℝ), 0 < s → s < 2 → ∀ l : ℕ, 1 ≤ l →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, 2 ≤ H →
      Integrable (fun t => (maximalWordSumTwo σ π H l t) ^ s) circleHaar ∧
      Integrable (fun t => (maximalWordSumOne σ π H l t) ^ s) circleHaar ∧
      (∫ t, (maximalWordSumTwo σ π H l t) ^ s ∂circleHaar) ≤
        C * (H : ℝ) ^ (s / 2 - maximalMomentSaving epsilon delta s) ∧
      (∫ t, (maximalWordSumOne σ π H l t) ^ s ∂circleHaar) ≤
        C * (H : ℝ) ^ (s / 2 - maximalMomentSaving epsilon delta s)
  carrier : Set FrequencyCircle
  carrier_measurable : MeasurableSet carrier
  carrier_dimension : dimH carrier ≤ ENNReal.ofReal (1 - delta)
  carrier_null : circleHaar carrier = 0
  carrier_two : IsCommonSpectralCarrier (outputSpaceTwo σ π) shiftTwo carrier
  carrier_one : IsCommonSpectralCarrier (outputSpaceOne σ π) shiftOne carrier

/-- Paper: e:binary. The conclusion consists of the full torus moment, the separate
moment on each fixed positive integral line, all word outputs, the common
carrier, and both upper exponents. It is proved in `SpectralGap/MasterE.lean`. -/
structure BinarySpectralConclusion (σ : Substitution (Fin 2)) (θ : ℝ) : Prop where
  torus : ∃ (C ε : ℝ), 0 ≤ C ∧ 0 < ε ∧
    (∀ n : ℕ, 1 ≤ n →
      Integrable (fun z => frobeniusNorm (additiveFourierProduct σ n z))
        (letterTorusHaar 2) ∧
      (∫ z, frobeniusNorm (additiveFourierProduct σ n z) ∂letterTorusHaar 2) ≤
        C * θ ^ ((n : ℝ) / 2) * Real.exp (-ε * n)) ∧
    (∀ᵐ z ∂letterTorusHaar 2,
      ExpGrowth.expGrowthSup (fun n =>
        ENNReal.ofReal (euclideanOperatorNorm (additiveFourierProduct σ n z))) ≤
          ((Real.log θ / 2 - ε : ℝ) : EReal))
  line : ∀ u : Fin 2 → ℕ, (∀ i, 0 < u i) →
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
  words : ∀ (b : ℕ) (π : WordOutput 2 b), NontrivialOutput π →
    Nonempty (WordSpectralConclusion σ θ π)

end GelfondSarnak.Spectral
