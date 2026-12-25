import GelfondSarnak.SpectralGap.WitMain
import GelfondSarnak.SpectralGap.AmpMain
import GelfondSarnak.SpectralGap.MomMain
import GelfondSarnak.SpectralGap.BinMain
import GelfondSarnak.SpectralGap.UniGap
import GelfondSarnak.SpectralGap.GapMain
import GelfondSarnak.Spectral.BinaryPerron
import GelfondSarnak.Spectral.Statements
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
import GelfondSarnak.Spectral.BinaryExample
import GelfondSarnak.Spectral.SingularityFromCarrier

/-!
# Theorem E (strict moments and singular spectra)

Paper: master:E. Final assembly of the parts of `SpectralGap`: the finite gap (e:finite-gap) from
the periodic test (e:period-test, `GapMain`) or the one-letter case (`UniGap`), the
amplification to torus and line products (e:torus-amplification, `AmpMain`), the period witness
(e:pisot-witness, e:irreducible-nonunit, `WitMain`), the binary non-Pisot case (e:binary,
`BinMain`) and the moment and word conclusions (e:pisot, eq:main-word-exception, `MomMain`, `Word*`). No GRH is
used.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory

/-- Paper: e:finite-gap in every irreducible case covered by master:E (Pisot, or `|det| ≥ 2`),
including one letter. -/
theorem finiteGap_irreducible {d : ℕ} (σ : Substitution (Fin d)) (θ : ℝ)
    (hprim : IsPrimitive σ) (hθ : IsPositivePerronValue σ θ) (hirr : IrreducibleIncidence σ)
    (hcase : PisotIncidence σ θ ∨ 2 ≤ |(rationalIncidence σ).det|) : FiniteGap σ θ := by
  rcases Nat.lt_or_ge d 2 with hd | hd
  · interval_cases d
    · exfalso
      exact (not_irreducible_one (M := Polynomial ℚ)) (by simpa [IrreducibleIncidence, Matrix.charpoly_isEmpty] using hirr)
    · exact finiteGap_one_letter σ θ hθ
  · obtain ⟨hhyp, q, hq, z, hz, ht⟩ := exists_periodTest hd σ θ hprim hθ hirr hcase
    exact finiteGap_of_periodTest hd σ θ hprim hθ hirr hhyp q hq z hz ht

/-- Paper: master:E and e:pisot, irreducible part: strict torus and line moments, almost
everywhere exponents, word outputs, maximal moments and the common carrier. -/
theorem masterE_irreducible {d : ℕ} (σ : Substitution (Fin d)) (θ : ℝ)
    (hprim : IsPrimitive σ) (hθ : IsPositivePerronValue σ θ) (hirr : IrreducibleIncidence σ)
    (hcase : PisotIncidence σ θ ∨ 2 ≤ |(rationalIncidence σ).det|) :
    SubstitutionSpectralConclusion σ θ := by
  have hgap := finiteGap_irreducible σ θ hprim hθ hirr hcase
  exact substitutionSpectralConclusion_of_products σ θ hprim hθ
    (torusProducts_of_finiteGap σ θ hprim hθ hirr hgap)
    (fun u hu => lineSubproducts_of_finiteGap σ θ hprim hθ hirr hgap u hu)

/-- Paper: master:E and e:pisot for irreducible Pisot substitutions. -/
theorem masterE_pisot {d : ℕ} (σ : Substitution (Fin d)) (θ : ℝ)
    (hprim : IsPrimitive σ) (hθ : IsPositivePerronValue σ θ) (hirr : IrreducibleIncidence σ)
    (hpisot : PisotIncidence σ θ) : SubstitutionSpectralConclusion σ θ :=
  masterE_irreducible σ θ hprim hθ hirr (Or.inl hpisot)

/-- Paper: master:E and e:binary. Every primitive substitution on two letters. -/
theorem masterE_binary (σ : Substitution (Fin 2)) (θ : ℝ) (hprim : IsPrimitive σ)
    (hθ : IsPositivePerronValue σ θ) : BinarySpectralConclusion σ θ := by
  by_cases h : IrreducibleIncidence σ ∧ PisotIncidence σ θ
  · exact binarySpectralConclusion_of_substitution σ θ (masterE_pisot σ θ hprim hθ h.1 h.2)
  · obtain ⟨ht, hl⟩ := binary_nonPisot_products σ θ hprim hθ h
    exact binarySpectralConclusion_of_substitution σ θ
      (substitutionSpectralConclusion_of_products σ θ hprim hθ ht hl)

/-- Paper: master:E, first sentence. Every primitive substitution on two letters has purely
singular spectrum: for every nontrivial word output and every shift-invariant probability on the
two-sided output space, every square-integrable observable has a singular spectral measure. -/
theorem primitive_binary_purelySingular_two (σ : Substitution (Fin 2)) (hprim : IsPrimitive σ)
    (b : ℕ) (π : WordOutput 2 b) (hπ : NontrivialOutput π)
    (μ : Measure (ℤ → Fin b)) (hProbability : IsProbabilityMeasure μ)
    (hSupport : μ (outputSpaceTwo σ π)ᶜ = 0) (hInvariant : MeasurePreserving shiftTwo μ μ) :
    HasPurelySingularSpectrum shiftTwo μ := by
  obtain ⟨θ, hθ⟩ := exists_positivePerron_of_primitive_binary σ hprim
  obtain ⟨h⟩ := (masterE_binary σ θ hprim hθ).words b π hπ
  exact wordConclusion_purelySingular_two σ θ π h μ hProbability hSupport hInvariant

/-- Paper: master:E, first sentence, one-sided systems. -/
theorem primitive_binary_purelySingular_one (σ : Substitution (Fin 2)) (hprim : IsPrimitive σ)
    (b : ℕ) (π : WordOutput 2 b) (hπ : NontrivialOutput π)
    (μ : Measure (ℕ → Fin b)) (hProbability : IsProbabilityMeasure μ)
    (hSupport : μ (outputSpaceOne σ π)ᶜ = 0) (hInvariant : MeasurePreserving shiftOne μ μ) :
    HasPurelySingularSpectrum shiftOne μ := by
  obtain ⟨θ, hθ⟩ := exists_positivePerron_of_primitive_binary σ hprim
  obtain ⟨h⟩ := (masterE_binary σ θ hprim hθ).words b π hπ
  exact wordConclusion_purelySingular_one σ θ π h μ hProbability hSupport hInvariant

end GelfondSarnak.Spectral
