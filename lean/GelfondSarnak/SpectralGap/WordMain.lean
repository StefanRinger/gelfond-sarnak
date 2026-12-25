import GelfondSarnak.SpectralGap.WordMoments
import GelfondSarnak.SpectralGap.WordCarrier

/-!
# Word outputs, maximal moments and the common carrier

Paper: e:word-transfer, e:maximal-strict and e:carrier, assembled in the exact form
`WordSpectralConclusion` from the simultaneous subproduct bounds on positive length lines.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory

/-- Paper: e:word-transfer, eq:main-word-exception, eq:main-word-moment and e:carrier. Simultaneous subproduct bounds
on every positive length line give the full word conclusion for every nontrivial word output. -/
theorem wordSpectralConclusion_of_lineSubproducts {d : ℕ} (σ : Substitution (Fin d)) (θ : ℝ)
    (hprim : IsPrimitive σ) (hθ : IsPositivePerronValue σ θ)
    (hline : ∀ u : Fin d → ℕ, (∀ i, 0 < u i) → LineSubproducts σ θ u)
    (b : ℕ) (π : WordOutput d b) (hπ : NontrivialOutput π) :
    Nonempty (WordSpectralConclusion σ θ π) := by
  obtain ⟨B, hB0, hB⟩ := wo_primitive_mem hprim
  obtain ⟨ε, δ, Ce, M, E, hε, _, hδ, hδ1, hCe, hM, hEm, hEb, hbound⟩ :=
    wo_pointwise hθ hB0 hB hπ (hline _ (wo_output_pos hB hπ))
  have hmaxTwo : ∀ (H l : ℕ), 1 ≤ H → 1 ≤ l → ∀ t ∉ E H,
      maximalWordSumTwo σ π H l t ≤ M * l * (H : ℝ) ^ (1 / 2 - ε) := fun H l hH hl t ht => by
    rw [maximalWordSumTwo_eq]
    exact woMax_le (by positivity) fun c hc => hbound H l hH hl t ht c (woFamilyTwo_admissible c hc)
  have hmaxOne : ∀ (H l : ℕ), 1 ≤ H → 1 ≤ l → ∀ t ∉ E H,
      maximalWordSumOne σ π H l t ≤ M * l * (H : ℝ) ^ (1 / 2 - ε) := fun H l hH hl t ht => by
    rw [maximalWordSumOne_eq]
    exact woMax_le (by positivity) fun c hc => hbound H l hH hl t ht c (woFamilyOne_admissible c hc)
  have hTwo : ∀ l, ∀ c ∈ woFamilyTwo σ π l, ∀ j, ‖c j‖ ≤ 1 := fun l c hc =>
    (woFamilyTwo_admissible c hc).1
  have hOne : ∀ l, ∀ c ∈ woFamilyOne σ π l, ∀ j, ‖c j‖ ≤ 1 := fun l c hc =>
    (woFamilyOne_admissible c hc).1
  exact ⟨{
    epsilon := ε
    delta := δ
    exceptionalConstant := Ce
    widthConstant := fun l => M * l
    exceptionalSet := E
    epsilon_pos := hε
    delta_pos := hδ
    delta_lt_one := hδ1
    exceptionalConstant_nonneg := hCe
    widthConstant_nonneg := fun l => by positivity
    maximal_continuous_two := fun H l => by
      rw [maximalWordSumTwo_eq]; exact continuous_woMax (hTwo l) H
    maximal_continuous_one := fun H l => by
      rw [maximalWordSumOne_eq]; exact continuous_woMax (hOne l) H
    exceptional_measurable := hEm
    exceptional_bound := fun H hH => hEb H (by omega)
    maximal_bound_two := fun H l hH hl t ht => hmaxTwo H l (by omega) hl t ht
    maximal_bound_one := fun H l hH hl t ht => hmaxOne H l (by omega) hl t ht
    interval_bound_two := fun H l hH hl t ht x hx a F hF => by
      rw [norm_cylinderSumTwo]
      exact hbound H l (by omega) hl t ht _ (woCoeffTwo_admissible hx a hF)
    interval_bound_one := fun H l hH hl t ht x hx a F hF => by
      rw [norm_cylinderSumOne]
      exact hbound H l (by omega) hl t ht _ (woCoeffOne_admissible hx a hF)
    moments := fun s hs hs2 l hl => by
      have hη : 0 < (1 - s / 2) * δ / 2 := by
        have : 0 < 1 - s / 2 := by linarith
        positivity
      obtain ⟨C₂, hC₂, h2⟩ := wo_second_moment hθ hB0 hB hπ hη l
      refine ⟨(M * l) ^ s + Ce + C₂, by positivity, fun H hH => ?_⟩
      have hH1 : 1 ≤ H := by omega
      rw [maximalWordSumTwo_eq, maximalWordSumOne_eq]
      refine ⟨woMax_rpow_integrable (hTwo l) H hs, woMax_rpow_integrable (hOne l) H hs, ?_, ?_⟩
      · exact wo_moments (hTwo l) hε hδ hCe (by positivity) hC₂ hs hs2 hH1 (hEm H) (hEb H hH1)
          (fun t ht => by rw [← maximalWordSumTwo_eq]; exact hmaxTwo H l hH1 hl t ht)
          (h2 _ woFamilyTwo_admissible H hH1)
      · exact wo_moments (hOne l) hε hδ hCe (by positivity) hC₂ hs hs2 hH1 (hEm H) (hEb H hH1)
          (fun t ht => by rw [← maximalWordSumOne_eq]; exact hmaxOne H l hH1 hl t ht)
          (h2 _ woFamilyOne_admissible H hH1)
    carrier := woCarrier E
    carrier_measurable := measurableSet_woCarrier E
    carrier_dimension := dimH_woCarrier hEm hCe hδ1 hEb
    carrier_null := circleHaar_woCarrier hEm hCe hδ hEb
    carrier_two := wo_carrier_two hε hM hbound
    carrier_one := wo_carrier_one hε hM hbound }⟩

end GelfondSarnak.Spectral
