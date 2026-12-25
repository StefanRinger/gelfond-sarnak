import GelfondSarnak.Spectral.Statements

set_option autoImplicit false

namespace GelfondSarnak.Spectral

open MeasureTheory

/-- Paper: e:carrier. A common null carrier yields pure singularity, including
existence of a spectral measure for every square-integrable observable. -/
theorem commonCarrier_purelySingular {X : Type*} [MeasurableSpace X]
    (S : Set X) (T : X → X) (D : Set FrequencyCircle)
    (hD : MeasurableSet D) (hNull : circleHaar D = 0)
    (hCarrier : IsCommonSpectralCarrier S T D)
    (μ : Measure X) (hProbability : IsProbabilityMeasure μ)
    (hSupport : μ Sᶜ = 0) (hInvariant : MeasurePreserving T μ μ) :
    HasPurelySingularSpectrum T μ := by
  obtain ⟨hExists, hAll⟩ := hCarrier μ hProbability hSupport hInvariant
  intro f hf
  obtain ⟨ν, hν⟩ := hExists f hf
  refine ⟨ν, hν, Dᶜ, hD.compl, hAll f hf ν hν, ?_⟩
  simpa only [compl_compl] using hNull

/-- Paper: e:carrier and e:binary. The two-sided conclusion extracted from the complete
conclusion for words and carriers. -/
theorem wordConclusion_purelySingular_two {d b : ℕ}
    (σ : Substitution (Fin d)) (θ : ℝ) (π : WordOutput d b)
    (h : WordSpectralConclusion σ θ π) (μ : Measure (ℤ → Fin b))
    (hProbability : IsProbabilityMeasure μ) (hSupport : μ (outputSpaceTwo σ π)ᶜ = 0)
    (hInvariant : MeasurePreserving shiftTwo μ μ) :
    HasPurelySingularSpectrum shiftTwo μ :=
  commonCarrier_purelySingular _ _ _ h.carrier_measurable h.carrier_null
    h.carrier_two μ hProbability hSupport hInvariant

/-- Paper: e:carrier and e:binary. The one-sided conclusion uses its own
invariant measure and the same output-dependent carrier. -/
theorem wordConclusion_purelySingular_one {d b : ℕ}
    (σ : Substitution (Fin d)) (θ : ℝ) (π : WordOutput d b)
    (h : WordSpectralConclusion σ θ π) (μ : Measure (ℕ → Fin b))
    (hProbability : IsProbabilityMeasure μ) (hSupport : μ (outputSpaceOne σ π)ᶜ = 0)
    (hInvariant : MeasurePreserving shiftOne μ μ) :
    HasPurelySingularSpectrum shiftOne μ :=
  commonCarrier_purelySingular _ _ _ h.carrier_measurable h.carrier_null
    h.carrier_one μ hProbability hSupport hInvariant

end GelfondSarnak.Spectral
