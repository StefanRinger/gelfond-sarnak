module

public import GelfondSarnak.Drawing.Upper.Spectral
public import GelfondSarnak.Fourier.TentSeries

@[expose] public section

/-! # The complete upper-window drawing law -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Drawing

open Fourier
open scoped BigOperators

/-- Paper: b:sp-upperdraw. Products of genuine circle tents are dominated by linear exponential
sums. -/
theorem tentWeight_fourier_bound {m B : ℕ} {rho : ℝ} (hrho : 0 < rho)
    (hrhoHalf : rho ≤ 1 / 2) (c : Fin m → ℝ) (u : Fin m → UnitAddCircle)
    (H : Fin B → ℂ) :
    ‖sampleMean (fun p => (tentWeight rho c u p : ℂ) * H p)‖ ≤ linearPeak H := by
  have hmass : HasSum (fun n : ℤ => ‖(tentCoefficient rho n : ℂ)‖) 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (tentCoefficient_nonneg hrho _)] using hasSum_tentCoefficient_one hrho hrhoHalf
  have h := spectral_product_bound (fun n => (tentCoefficient rho n : ℂ))
    (fun x => (circleTent rho x : ℂ)) (hasSum_circleTent hrho hrhoHalf) hmass
    m B c u H (linearPeak H) (linearSampleMean_le_peak H)
  simpa only [tentWeight, Complex.ofReal_prod] using h

/-- Paper: b:sp-upperdraw. The normalized tensor-tent law has the exact loss `rho^(-m)`. -/
theorem normalized_tentWeight_fourier_bound {m B : ℕ} (hB : 0 < B) {rho : ℝ}
    (hrho : 0 < rho) (hrhoHalf : rho ≤ 1 / 2) (c : Fin m → ℝ)
    (u : Fin m → UnitAddCircle) (hmean : rho ^ m ≤ weightMean (B := B) (tentWeight rho c u))
    (hpos : 0 < ∑ p : Fin B, tentWeight rho c u p) (H : Fin B → ℂ) :
    ‖(normalizedLaw (tentWeight rho c u) (tentWeight_nonneg rho c u) hpos).complex H‖ ≤
      (rho ^ m)⁻¹ * linearPeak H :=
  norm_normalizedLaw_complex_le hB _ (tentWeight_nonneg rho c u) hpos H
    (pow_pos hrho _) hmean (tentWeight_fourier_bound hrho hrhoHalf c u H)

/-- Paper: b:sp-upperdraw. The full law is chosen before all future integer tuples and all test
functions. -/
theorem upper_draw {m k B s Q : ℕ} (hB : 0 < B) (hQ : 4 ≤ Q) (U : ℝ)
    (hU : 1 ≤ U) (c : Fin m → ℝ) (alpha : Fin m → Fin k → ℕ)
    (hdegree : ∀ j, ∑ i, alpha j i ≤ s - 1) :
    ∃ law : FiniteLaw (Fin B),
      (∀ p p' : Fin B, 0 < law.weight p → 0 < law.weight p' →
        ∀ z : Fin k → ℤ, (∀ i, |(z i : ℝ)| ≤ U) →
          circleNorm (((p.val : ℝ) - p'.val) * listedPolynomial c alpha z) ≤
            2 * (m : ℝ) / (Q : ℝ) ^ 2) ∧
      (∀ H : Fin B → ℂ, ‖law.complex H‖ ≤
        (upperRadius Q U (s - 1) ^ m)⁻¹ * linearPeak H) := by
  let rho := upperRadius Q U (s - 1)
  have hrho : 0 < rho := upperRadius_pos (by omega) hU _
  have hrhoHalf : rho ≤ 1 / 2 := upperRadius_le_half (by omega) hU _
  obtain ⟨u, hmean⟩ := exists_tentCentres hB hrho hrhoHalf c
  have hpos : 0 < ∑ p : Fin B, tentWeight rho c u p :=
    (weightMean_pos_iff hB _).mp ((pow_pos hrho m).trans_le hmean)
  let law := normalizedLaw (tentWeight rho c u) (tentWeight_nonneg rho c u) hpos
  refine ⟨law, ?_, ?_⟩
  · intro p p' hp hp' z hz
    have hpw : tentWeight rho c u p ≠ 0 :=
      ((normalizedLaw_weight_pos_iff _ _ _ p).mp hp).ne'
    have hpw' : tentWeight rho c u p' ≠ 0 :=
      ((normalizedLaw_weight_pos_iff _ _ _ p').mp hp').ne'
    exact upperRadius_support_bound (by omega) hU c alpha hdegree u p p' hpw hpw' z hz
  · intro H
    exact normalized_tentWeight_fourier_bound hB hrho hrhoHalf c u hmean hpos H

/-- Paper: b:sp-upperdraw. Shifting every sample from `p` to `p+1` preserves the norm of every
linear Fourier test. -/
theorem norm_positive_linearSampleMean {B : ℕ} (H : Fin B → ℂ) (xi : ℝ) :
    ‖sampleMean (fun p => H p * e (xi * ((p.val : ℝ) + 1)))‖ =
      ‖linearSampleMean H xi‖ := by
  have he : sampleMean (fun p => H p * e (xi * ((p.val : ℝ) + 1))) =
      linearSampleMean H xi * e xi := by
    unfold linearSampleMean sampleMean
    dsimp only
    simp_rw [mul_add, mul_one, e_add, ← mul_assoc]
    rw [← Finset.sum_mul]
    ring
  rw [he, norm_mul, norm_e, mul_one]

/-- Paper: b:sp-upperdraw. Equivalent positive-reader convention, useful for the `1,...,B` draws in
van der Corput. -/
theorem upper_draw_positive {m k B s Q : ℕ} (hB : 0 < B) (hQ : 4 ≤ Q) (U : ℝ)
    (hU : 1 ≤ U) (c : Fin m → ℝ) (alpha : Fin m → Fin k → ℕ)
    (hdegree : ∀ j, ∑ i, alpha j i ≤ s - 1) :
    ∃ law : FiniteLaw (Fin B),
      (∀ p p' : Fin B, 0 < law.weight p → 0 < law.weight p' →
        ∀ z : Fin k → ℤ, (∀ i, |(z i : ℝ)| ≤ U) →
          circleNorm ((((p.val : ℝ) + 1) - ((p'.val : ℝ) + 1)) * listedPolynomial c alpha z) ≤
            2 * (m : ℝ) / (Q : ℝ) ^ 2) ∧
      (∀ H : Fin B → ℂ, ‖law.complex H‖ ≤ (upperRadius Q U (s - 1) ^ m)⁻¹ *
        ⨆ xi : ℝ, ‖sampleMean (fun p => H p * e (xi * ((p.val : ℝ) + 1)))‖) := by
  obtain ⟨law, hsupport, hfourier⟩ := upper_draw hB hQ U hU c alpha hdegree
  refine ⟨law, ?_, ?_⟩
  · intro p p' hp hp' z hz
    simpa only [add_sub_add_right_eq_sub] using hsupport p p' hp hp' z hz
  · intro H
    simpa only [norm_positive_linearSampleMean, linearPeak] using hfourier H

end GelfondSarnak.Drawing
