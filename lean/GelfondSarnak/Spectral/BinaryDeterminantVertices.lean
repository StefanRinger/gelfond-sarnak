import GelfondSarnak.Spectral.PrefixFourierCoefficients

/-!
# The original binary determinant vertex coefficient bound

The exact determinant identity turns multiplication by one character
difference into the difference of two original word-prefix polynomials.
A common exposing perturbation isolates a coefficient of the original
determinant and one of the two unit coefficients of that character
difference. The resulting determinant coefficient has modulus at most one.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open scoped BigOperators

private theorem characterDifference_polynomial {d : ℕ}
    (e : Fin d → ℤ) (he : e ≠ 0) :
    torusPhase 0 - torusPhase e =
      torusPolynomial {0, e} (fun k => if k = 0 then (1 : ℂ) else -1) := by
  classical
  simp [torusPolynomial, he, Ne.symm he, sub_eq_add_neg]
  exact (neg_one_smul ℂ (torusPhase e)).symm

/-- Paper: eq:main-binary-determinant. A uniform original coefficient bound for
the product of a polynomial with a nontrivial character difference
bounds every exposed original coefficient of the polynomial itself. -/
theorem exposed_coefficient_bound_of_character_difference {d : ℕ}
    (D : C((Fin d → FrequencyCircle), ℂ))
    (hD : (Function.support (torusFourierCoeff D)).Finite)
    (e : Fin d → ℤ) (he : e ≠ 0) (B : ℝ)
    (hbound : ∀ k, ‖torusFourierCoeff
      ((torusPhase 0 - torusPhase e) * D : C((Fin d → FrequencyCircle), ℂ)) k‖ ≤ B)
    (k : Fin d → ℤ) (hk : IsFrequencyVertex hD.toFinset k) :
    ‖torusFourierCoeff D k‖ ≤ B := by
  classical
  obtain ⟨ell₀, hk⟩ := hk
  let S := hD.toFinset
  let E : Finset (Fin d → ℤ) := {0, e}
  let W := S ∪ E
  have hSW : S ⊆ W := Finset.subset_union_left
  have hEW : E ⊆ W := Finset.subset_union_right
  obtain ⟨ell, hinj, href⟩ := exists_frequency_exposing_refinement W ell₀
  have hk' : IsExposedFrequency S ell k :=
    isExposedFrequency_of_refinement W S hSW ell₀ ell href k hk
  obtain ⟨r, hr⟩ := exists_exposed_frequency_of_injOn E (by simp [E]) ell (hinj.mono hEW)
  let c : (Fin d → ℤ) → ℂ := fun j => if j = 0 then 1 else -1
  have hprod := torusFourierCoeff_exposed_product E S c (torusFourierCoeff D) ell r k hr hk'
  have hDexp : D = torusPolynomial S (torusFourierCoeff D) := finite_torusFourier_expansion D hD
  have hEexp : torusPhase 0 - torusPhase e = torusPolynomial E c :=
    characterDifference_polynomial e he
  rw [← hDexp, ← hEexp] at hprod
  have hc : ‖c r‖ = 1 := by by_cases hr0 : r = 0 <;> simp [c, hr0]
  have hb := hbound (r + k)
  rw [hprod, norm_mul, hc, one_mul] at hb
  exact hb

/-- Paper: eq:main-binary-determinant. The determinant of the actual binary
Fourier matrix, as an original continuous torus polynomial. -/
def binaryTorusDeterminant (σ : Substitution (Fin 2)) :
    C((Fin 2 → FrequencyCircle), ℂ) :=
  originalWordFourier (σ 0) 0 * originalWordFourier (σ 1) 1 -
    originalWordFourier (σ 0) 1 * originalWordFourier (σ 1) 0

/-- Paper: eq:main-binary-determinant. The continuous determinant definition is
exactly the original Fourier-matrix determinant at each original point. -/
theorem binaryTorusDeterminant_apply (σ : Substitution (Fin 2))
    (z : Fin 2 → FrequencyCircle) :
    binaryTorusDeterminant σ z = (fourierMatrix σ (fun i => fourier 1 (z i))).det := by
  simp only [binaryTorusDeterminant, ContinuousMap.sub_apply, ContinuousMap.mul_apply,
    originalWordFourier, ContinuousMap.coe_mk, Matrix.det_fin_two, fourierMatrix]

/-- Paper: eq:main-binary-determinant. The original binary Fourier determinant
has actual finite Haar Fourier support. -/
theorem finite_fourier_support_binaryTorusDeterminant (σ : Substitution (Fin 2)) :
    (Function.support (torusFourierCoeff (binaryTorusDeterminant σ))).Finite := by
  apply finite_fourier_support_sub
  · exact finite_fourier_support_mul _ _ (finite_fourier_support_originalWordFourier _ _)
      (finite_fourier_support_originalWordFourier _ _)
  · exact finite_fourier_support_mul _ _ (finite_fourier_support_originalWordFourier _ _)
      (finite_fourier_support_originalWordFourier _ _)

/-- Paper: eq:main-binary-determinant. The original determinant identity holds
as an equality of actual continuous functions with their original
integral frequency variables. -/
theorem binaryTorusDeterminant_character_difference (σ : Substitution (Fin 2)) :
    (torusPhase 0 - torusPhase (Pi.single (1 : Fin 2) (1 : ℤ))) * binaryTorusDeterminant σ =
      originalWordFourier (σ 0 ++ σ 1) 0 - originalWordFourier (σ 1 ++ σ 0) 0 := by
  ext z
  have h := binary_fourierDeterminant_identity σ (fun i => fourier 1 (z i))
  simpa [ContinuousMap.sub_apply, ContinuousMap.mul_apply, binaryTorusDeterminant_apply,
    torusPhase, Fin.prod_univ_two, fourier_zero, originalWordFourier] using h

/-- Paper: e:binary-full-gap. Every original exposed coefficient
of the actual determinant of any binary substitution has modulus at most
one. No primitivity, expansion, irreducibility, or spectral gap is assumed. -/
theorem binaryTorusDeterminant_exposed_coefficient_bound (σ : Substitution (Fin 2))
    (k : Fin 2 → ℤ)
    (hk : IsFrequencyVertex (finite_fourier_support_binaryTorusDeterminant σ).toFinset k) :
    ‖torusFourierCoeff (binaryTorusDeterminant σ) k‖ ≤ 1 := by
  apply exposed_coefficient_bound_of_character_difference (binaryTorusDeterminant σ)
    (finite_fourier_support_binaryTorusDeterminant σ) (Pi.single (1 : Fin 2) (1 : ℤ))
    (by intro h; have hh := congrFun h (1 : Fin 2); norm_num at hh) 1 _ k hk
  intro j
  rw [binaryTorusDeterminant_character_difference]
  exact originalWordFourier_sub_coefficient_norm_le_one _ _ _ _

end GelfondSarnak.Spectral
