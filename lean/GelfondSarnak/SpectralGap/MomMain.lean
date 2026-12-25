import GelfondSarnak.SpectralGap.MomCore
import GelfondSarnak.SpectralGap.Interface
import GelfondSarnak.SpectralGap.WordMain
import GelfondSarnak.Spectral.PerronParseval
import GelfondSarnak.Spectral.PrefixParseval

/-!
# The substitution spectral conclusion from product large deviations

Paper: e:torus-amplification, e:line, e:pisot and e:binary (assembly). The full-torus and line
first moments and almost sure upper exponents follow from the exponential large-deviation bounds by
Parseval and Borel--Cantelli; the word conclusion is `wordSpectralConclusion_of_lineSubproducts`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory
open scoped BigOperators Matrix

variable {d : ℕ}

theorem momContinuous_product (σ : Substitution (Fin d)) (n : ℕ) :
    Continuous (fun z => additiveFourierProduct σ n z) := by
  refine continuous_matrix fun i j => ?_
  exact continuous_wordFourier
    (fun (z : Fin d → FrequencyCircle) a => (fourier 1 (z a) : ℂ))
    (fun a => (fourier (T := (1 : ℝ)) 1).continuous.comp (continuous_apply a)) _ j

theorem momContinuous_norm (σ : Substitution (Fin d)) (n : ℕ) :
    Continuous (fun z => frobeniusNorm (additiveFourierProduct σ n z)) := by
  have h := momContinuous_product σ n
  unfold frobeniusNorm
  refine Real.continuous_sqrt.comp ?_
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact (h.matrix_elem i j).norm.pow 2

theorem momContinuous_line (σ : Substitution (Fin d)) (n : ℕ) (u : Fin d → ℕ) :
    Continuous (fun t : FrequencyCircle =>
      frobeniusNorm (additiveFourierProduct σ n (fun i => u i • t))) :=
  (momContinuous_norm σ n).comp (continuous_pi fun _ => continuous_id.nsmul _)

/-- Paper: e:torus-amplification, e:line, e:pisot and e:binary. Exponential large deviations
for the full-torus products and simultaneous subproduct bounds on every positive line give the
analytic, word and carrier conclusions. -/
theorem substitutionSpectralConclusion_of_products {d : ℕ} (σ : Substitution (Fin d)) (θ : ℝ)
    (hprim : IsPrimitive σ) (hθ : IsPositivePerronValue σ θ)
    (htorus : TorusProducts σ θ)
    (hline : ∀ u : Fin d → ℕ, (∀ i, 0 < u i) → LineSubproducts σ θ u) :
    SubstitutionSpectralConclusion σ θ := by
  obtain ⟨C₀, -, hC₀⟩ := perron_fourier_second_moments σ θ hθ
  refine ⟨?_, ?_, fun b π hπ => wordSpectralConclusion_of_lineSubproducts σ θ hprim hθ hline b π hπ⟩
  · obtain ⟨C, c, ω, hC, hc, hω, hE⟩ := htorus
    have hint : ∀ n, Integrable (fun z => frobeniusNorm (additiveFourierProduct σ n z))
        (letterTorusHaar d) := fun n =>
      (momContinuous_norm σ n).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : ∀ n, Integrable (fun z => frobeniusNorm (additiveFourierProduct σ n z) ^ 2)
        (letterTorusHaar d) := fun n =>
      ((momContinuous_norm σ n).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    obtain ⟨C', ε, hC', hε, hmom, hae⟩ := momAbstract (letterTorusHaar d) θ hθ.1
      (fun n z => frobeniusNorm (additiveFourierProduct σ n z))
      (fun n z => euclideanOperatorNorm (additiveFourierProduct σ n z)) hint hint2 C₀
      (fun n => (hC₀ n).1) (fun n z => momOp_le_frobenius _) C c ω hC hc hω hE
    exact ⟨C', ε, hC', hε, fun n hn => ⟨hint n, hmom n hn⟩, hae⟩
  · intro u hu
    obtain ⟨C, c, a, ω, hC, hc, ha, hω, haω, hE⟩ := hline u hu
    have hint : ∀ n, Integrable (fun t : FrequencyCircle =>
        frobeniusNorm (additiveFourierProduct σ n (fun i => u i • t))) circleHaar := fun n =>
      (momContinuous_line σ n u).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : ∀ n, Integrable (fun t : FrequencyCircle =>
        frobeniusNorm (additiveFourierProduct σ n (fun i => u i • t)) ^ 2) circleHaar := fun n =>
      ((momContinuous_line σ n u).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hE' : ∀ n : ℕ, 1 ≤ n → ∃ E : Set FrequencyCircle, MeasurableSet E ∧
        circleHaar E ≤ ENNReal.ofReal (C * Real.exp (-c * n)) ∧
        ∀ t ∉ E, frobeniusNorm (additiveFourierProduct σ n (fun i => u i • t)) ≤
          C * Real.exp ((a + ω) * n) := by
      intro n hn
      obtain ⟨E, hEm, hEμ, hEb⟩ := hE n hn
      refine ⟨E, hEm, hEμ, fun t ht => ?_⟩
      have h := hEb t ht 0 n (by omega)
      simp only [Function.iterate_zero, id] at h
      calc _ ≤ C * Real.exp (a * n) * Real.exp (ω * n) := h
        _ = C * Real.exp ((a + ω) * n) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
    obtain ⟨C', ε, hC', hε, hmom, hae⟩ := momAbstract circleHaar θ hθ.1
      (fun n t => frobeniusNorm (additiveFourierProduct σ n (fun i => u i • t)))
      (fun n t => euclideanOperatorNorm (additiveFourierProduct σ n (fun i => u i • t)))
      hint hint2 C₀ (fun n => (hC₀ n).2.1 u hu) (fun n t => momOp_le_frobenius _)
      C c (a + ω) hC hc haω hE'
    exact ⟨C', ε, hC', hε, fun n hn => ⟨hint n, hmom n hn⟩, hae⟩

/-- Paper: e:binary. For two letters the substitution conclusion is the binary conclusion. -/
theorem binarySpectralConclusion_of_substitution (σ : Substitution (Fin 2)) (θ : ℝ)
    (h : SubstitutionSpectralConclusion σ θ) : BinarySpectralConclusion σ θ :=
  ⟨h.torus, h.line, h.words⟩

end GelfondSarnak.Spectral
