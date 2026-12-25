import GelfondSarnak.Spectral.SquaredPolynomialObstruction

/-!
# Actual finite support of squared-modulus polynomials

The original coefficient convolution confines every nonzero product
frequency to the sum of the original finite supports. Applied to a
polynomial and its actual conjugate, this constructs the finite Fourier
representation of the actual squared modulus required by scalar transfer.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open scoped BigOperators

/-- Paper: e:scalar. A displayed finite original torus polynomial
has actual finite Haar Fourier support, including when some displayed
coefficients vanish. -/
theorem finite_fourier_support_torusPolynomial {d : ℕ}
    (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    (Function.support (torusFourierCoeff (torusPolynomial S c))).Finite := by
  classical
  apply S.finite_toSet.subset
  intro k hk
  by_contra h
  apply hk
  exact (torusFourierCoeff_polynomial S c k).trans (if_neg h)

/-- Paper: e:scalar. Multiplication by an original polynomial
preserves actual finite Haar Fourier support. The support containment
is proved from the original coefficient convolution. -/
theorem finite_fourier_support_torusPolynomial_mul {d : ℕ}
    (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (g : C((Fin d → FrequencyCircle), ℂ))
    (hg : (Function.support (torusFourierCoeff g)).Finite) :
    (Function.support (torusFourierCoeff (torusPolynomial S c * g))).Finite := by
  classical
  let U := (S ×ˢ hg.toFinset).image (fun p => p.1 + p.2)
  apply U.finite_toSet.subset
  intro k hk
  obtain ⟨a, ha, hb⟩ := torusFourierCoeff_polynomial_mul_nonzero S c g k hk
  exact Finset.mem_image.mpr ⟨(a, k - a),
    Finset.mem_product.mpr ⟨ha, hg.mem_toFinset.mpr hb⟩, by dsimp; abel⟩

/-- Paper: e:scalar. The actual squared modulus of every original
finite torus polynomial has actual finite Haar Fourier support. -/
theorem finite_fourier_support_squared_torusPolynomial {d : ℕ}
    (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    (Function.support (torusFourierCoeff (complexSquaredNorm (torusPolynomial S c)))).Finite := by
  rw [complexSquaredNorm_eq_mul_conjugate, torusConjugate_polynomial]
  exact finite_fourier_support_torusPolynomial_mul S c _
    (finite_fourier_support_torusPolynomial _ _)

/-- Paper: e:scalar. The actual squared-modulus multiplier has
a finite original Fourier expansion, constructed from its original
coefficients and the complete Haar Fourier theorem. -/
theorem squared_torusPolynomial_expansion {d : ℕ}
    (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    ∃ Q : Finset (Fin d → ℤ), ∃ b : (Fin d → ℤ) → ℂ,
      complexSquaredNorm (torusPolynomial S c) = torusPolynomial Q b := by
  let hfinite := finite_fourier_support_squared_torusPolynomial S c
  exact ⟨hfinite.toFinset, torusFourierCoeff (complexSquaredNorm (torusPolynomial S c)),
    finite_torusFourier_expansion _ hfinite⟩

end GelfondSarnak.Spectral
