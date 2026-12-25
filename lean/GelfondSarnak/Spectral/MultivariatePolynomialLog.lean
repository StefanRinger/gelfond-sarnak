import GelfondSarnak.Spectral.TorusAffineIntegration

/-!
# Logarithmic integrability on the original full letter torus

A separating integral direction reduces a fixed nonzero trigonometric
polynomial to actual affine circle polynomials. Their degrees and the
norm of one nonzero coefficient are uniform over every basepoint. The
one-dimensional Mahler bound gives a uniform logarithmic L1 bound, and
Haar-preserving affine averaging transfers it back to the full torus.

No log-integrability, zero-set, or common-frequency assumption is added
to the original assertion for a single finite nonzero polynomial.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory Polynomial
open scoped BigOperators

/-- Paper: e:scalar. Every nonzero trigonometric polynomial on the
original full letter torus has an integrable real log norm and is
nonzero almost everywhere, in every finite dimension. -/
theorem multivariate_torus_polynomial_log_data {d : ℕ}
    (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (hne : (∑ k ∈ S, c k • torusPhase k : C((Fin d → FrequencyCircle), ℂ)) ≠ 0) :
    Integrable
      (fun x => Real.log ‖(∑ k ∈ S, c k • torusPhase k : C((Fin d → FrequencyCircle), ℂ)) x‖)
      (letterTorusHaar d) ∧
    ∀ᵐ x ∂letterTorusHaar d,
      (∑ k ∈ S, c k • torusPhase k : C((Fin d → FrequencyCircle), ℂ)) x ≠ 0 := by
  classical
  let f : C((Fin d → FrequencyCircle), ℂ) := ∑ k ∈ S, c k • torusPhase k
  have hf (x : Fin d → FrequencyCircle) : f x = ∑ k ∈ S, c k * torusPhase k x := by
    simp only [f, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  obtain ⟨k₀, hk₀, hc₀⟩ : ∃ k ∈ S, c k ≠ 0 := by
    by_contra h
    push_neg at h
    apply hne
    apply Finset.sum_eq_zero
    intro k hk
    rw [h k hk]
    exact _root_.zero_smul ℂ (torusPhase k)
  obtain ⟨v, hsep⟩ := exists_integer_frequency_separator S
  change Set.InjOn (integerLineFrequency v) (↑S : Set _) at hsep
  obtain ⟨M, N, hMN⟩ := exists_affine_frequency_shift S v
  have hshift (k) (hk : k ∈ S) := (hMN k hk).1
  have hdegree (k) (hk : k ∈ S) := (hMN k hk).2
  let p (x : Fin d → FrequencyCircle) := affineRestrictionPolynomial S c v M x
  let n₀ := (integerLineFrequency v k₀ + M).toNat
  have hpcoeff (x : Fin d → FrequencyCircle) : ‖(p x).coeff n₀‖ = ‖c k₀‖ := by
    rw [affineRestrictionPolynomial_coeff S c v M hsep hshift x k₀ hk₀,
      norm_mul, torusPhase_norm, mul_one]
  have hpne (x : Fin d → FrequencyCircle) : p x ≠ 0 := by
    intro h
    have hn := hpcoeff x
    rw [h, coeff_zero, norm_zero] at hn
    exact (norm_ne_zero_iff.mpr hc₀) hn.symm
  have hpnorm (x : Fin d → FrequencyCircle) (t : FrequencyCircle) :
      ‖(p x).eval (fourier 1 t)‖ = ‖f (torusAffineLine v x t)‖ := by
    rw [hf]
    exact affineRestrictionPolynomial_norm S c v M hshift x t
  let B : ℝ := ∑ k ∈ S, ‖c k‖
  have hB : 0 ≤ B := Finset.sum_nonneg (fun k _ => norm_nonneg (c k))
  have hfbound (x : Fin d → FrequencyCircle) : ‖f x‖ ≤ B := by
    rw [hf]
    calc
      ‖∑ k ∈ S, c k * torusPhase k x‖ ≤ ∑ k ∈ S, ‖c k * torusPhase k x‖ := norm_sum_le _ _
      _ = B := by simp only [norm_mul, torusPhase_norm, mul_one, B]
  have hline (x : Fin d → FrequencyCircle) :
      Integrable (fun t => Real.log ‖f (torusAffineLine v x t)‖) circleHaar := by
    simpa only [hpnorm x] using integrable_log_norm_polynomial_circle (p x)
  have hbound (x : Fin d → FrequencyCircle) :
      (∫ t : FrequencyCircle, |Real.log ‖f (torusAffineLine v x t)‖| ∂circleHaar) ≤
        2 * B - Real.log (‖c k₀‖ / (2 : ℝ) ^ N) := by
    have hb := polynomial_circle_log_norm_l1_bound (p x) N n₀
      (affineRestrictionPolynomial_degree_le S c v M N hdegree x)
      ‖c k₀‖ B (norm_pos_iff.mpr hc₀) hB (le_of_eq (hpcoeff x).symm)
      (fun t => (hpnorm x t).trans_le (hfbound (torusAffineLine v x t)))
    simpa only [hpnorm x] using hb
  refine ⟨torus_log_integrable_of_affine_bound f v _ hline hbound, ?_⟩
  apply torus_nonzero_ae_of_affine f v
  intro x
  filter_upwards [polynomial_circle_nonzero_ae (p x) (hpne x)] with t ht
  apply norm_ne_zero_iff.mp
  rw [← hpnorm x t]
  exact norm_ne_zero_iff.mpr ht

/-- Paper: e:scalar. The actual real logarithm of any fixed nonzero
finite torus trigonometric polynomial is integrable. -/
theorem multivariate_torus_polynomial_log_integrable {d : ℕ}
    (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (hne : (∑ k ∈ S, c k • torusPhase k : C((Fin d → FrequencyCircle), ℂ)) ≠ 0) :
    Integrable
      (fun x => Real.log ‖(∑ k ∈ S, c k • torusPhase k : C((Fin d → FrequencyCircle), ℂ)) x‖)
      (letterTorusHaar d) :=
  (multivariate_torus_polynomial_log_data S c hne).1

/-- Paper: e:scalar. The zero set of a fixed nonzero finite torus
trigonometric polynomial has original Haar measure zero. -/
theorem multivariate_torus_polynomial_nonzero_ae {d : ℕ}
    (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (hne : (∑ k ∈ S, c k • torusPhase k : C((Fin d → FrequencyCircle), ℂ)) ≠ 0) :
    ∀ᵐ x ∂letterTorusHaar d,
      (∑ k ∈ S, c k • torusPhase k : C((Fin d → FrequencyCircle), ℂ)) x ≠ 0 :=
  (multivariate_torus_polynomial_log_data S c hne).2

end GelfondSarnak.Spectral
