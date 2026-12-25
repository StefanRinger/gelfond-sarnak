import GelfondSarnak.Spectral.FourierPolynomialSupport

/-!
# Original product coefficients at exposed frequencies

An exposing additive functional singles out one original frequency in
each finite polynomial. The coefficient of a product at the sum of the
exposed frequencies has exactly one contribution. The statements use
the actual torus functions and their actual Haar Fourier coefficients.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open scoped BigOperators

/-- Paper: e:scalar. The actual finite trigonometric polynomial
specified by its original integral frequencies and coefficient table. -/
def torusPolynomial {d : ℕ} (S : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) : C((Fin d → FrequencyCircle), ℂ) :=
  ∑ k ∈ S, c k • torusPhase k

/-- Paper: e:scalar, exposed-vertex step. An original frequency is
uniquely exposed in the finite support by the given additive functional. -/
def IsExposedFrequency {d : ℕ} (S : Finset (Fin d → ℤ))
    (ell : (Fin d → ℤ) →+ ℝ) (k : Fin d → ℤ) : Prop :=
  k ∈ S ∧ ∀ a ∈ S, ell a ≤ ell k ∧ (ell k ≤ ell a → a = k)

private theorem polynomial_nonzero_coefficient_mem {d : ℕ}
    (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) (k : Fin d → ℤ)
    (hk : torusFourierCoeff (torusPolynomial S c) k ≠ 0) : k ∈ S := by
  classical
  by_contra h
  apply hk
  exact (torusFourierCoeff_polynomial S c k).trans (if_neg h)

/-- Paper: e:scalar, exposed-vertex step. Every nonzero original
coefficient of a product lies below the sum of the original support
heights for any additive exposing functional. -/
theorem polynomial_product_frequency_height {d : ℕ}
    (S T : Finset (Fin d → ℤ)) (c b : (Fin d → ℤ) → ℂ)
    (ell : (Fin d → ℤ) →+ ℝ) (U V : ℝ)
    (hS : ∀ a ∈ S, ell a ≤ U) (hT : ∀ a ∈ T, ell a ≤ V)
    (k : Fin d → ℤ)
    (hk : torusFourierCoeff (torusPolynomial S c * torusPolynomial T b) k ≠ 0) :
    ell k ≤ U + V := by
  obtain ⟨a, ha, hb⟩ := torusFourierCoeff_polynomial_mul_nonzero S c
    (torusPolynomial T b) k hk
  have hbmem := polynomial_nonzero_coefficient_mem T b (k - a) hb
  have h₁ := hS a ha
  have h₂ := hT (k - a) hbmem
  rw [map_sub] at h₂
  linarith

/-- Paper: e:scalar, exposed-vertex step. The original coefficient
at the sum of two commonly exposed frequencies is exactly the product
of their original coefficients; all other contributions vanish. -/
theorem torusFourierCoeff_exposed_product {d : ℕ}
    (S T : Finset (Fin d → ℤ)) (c b : (Fin d → ℤ) → ℂ)
    (ell : (Fin d → ℤ) →+ ℝ) (k l : Fin d → ℤ)
    (hk : IsExposedFrequency S ell k) (hl : IsExposedFrequency T ell l) :
    torusFourierCoeff (torusPolynomial S c * torusPolynomial T b) (k + l) =
      c k * b l := by
  classical
  change torusFourierCoeff ((∑ a ∈ S, c a • torusPhase a) * torusPolynomial T b) (k + l) = _
  rw [torusFourierCoeff_polynomial_mul]
  calc
    (∑ a ∈ S, c a * torusFourierCoeff (torusPolynomial T b) (k + l - a)) =
        c k * torusFourierCoeff (torusPolynomial T b) (k + l - k) := by
      apply Finset.sum_eq_single k
      · intro a ha hne
        by_cases hz : torusFourierCoeff (torusPolynomial T b) (k + l - a) = 0
        · rw [hz, mul_zero]
        · have hb := polynomial_nonzero_coefficient_mem T b (k + l - a) hz
          have he := (hl.2 _ hb).1
          simp only [map_sub, map_add] at he
          exact (hne ((hk.2 a ha).2 (by linarith))).elim
      · exact fun hn => (hn hk.1).elim
    _ = c k * b l := by
      have he : k + l - k = l := by abel
      rw [he]
      exact congrArg (fun z => c k * z)
        ((torusFourierCoeff_polynomial T b l).trans (if_pos hl.1))

/-- Paper: e:scalar, exposed-vertex step. The original triple
product has a single contribution at the sum of three commonly exposed
frequencies. This is the actual coefficient identity for `D * conj D * h`. -/
theorem torusFourierCoeff_exposed_triple_product {d : ℕ}
    (S T U : Finset (Fin d → ℤ)) (c b a : (Fin d → ℤ) → ℂ)
    (ell : (Fin d → ℤ) →+ ℝ) (k l m : Fin d → ℤ)
    (hk : IsExposedFrequency S ell k) (hl : IsExposedFrequency T ell l)
    (hm : IsExposedFrequency U ell m) :
    torusFourierCoeff
      (torusPolynomial S c * (torusPolynomial T b * torusPolynomial U a)) (k + l + m) =
        c k * (b l * a m) := by
  classical
  change torusFourierCoeff ((∑ v ∈ S, c v • torusPhase v) *
    (torusPolynomial T b * torusPolynomial U a)) (k + l + m) = _
  rw [torusFourierCoeff_polynomial_mul]
  calc
    (∑ v ∈ S, c v * torusFourierCoeff
        (torusPolynomial T b * torusPolynomial U a) (k + l + m - v)) =
      c k * torusFourierCoeff (torusPolynomial T b * torusPolynomial U a) (k + l + m - k) := by
        apply Finset.sum_eq_single k
        · intro v hv hne
          by_cases hz : torusFourierCoeff
              (torusPolynomial T b * torusPolynomial U a) (k + l + m - v) = 0
          · rw [hz, mul_zero]
          · have he := polynomial_product_frequency_height T U b a ell (ell l) (ell m)
              (fun j hj => (hl.2 j hj).1) (fun j hj => (hm.2 j hj).1) _ hz
            simp only [map_sub, map_add] at he
            exact (hne ((hk.2 v hv).2 (by linarith))).elim
        · exact fun hn => (hn hk.1).elim
    _ = c k * (b l * a m) := by
      have he : k + l + m - k = l + m := by abel
      rw [he, torusFourierCoeff_exposed_product T U b a ell l m hl hm]

end GelfondSarnak.Spectral
