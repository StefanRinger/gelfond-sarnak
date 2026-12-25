import GelfondSarnak.Spectral.FinitePhaseCompact

/-!
# Actual integral-frequency characters on the letter torus

The finite phase coefficient and compactness results are instantiated on
the original product Haar measure. Distinct integral frequency rows give
orthogonal unit phases, including negative frequencies and the zero row.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory
open scoped BigOperators ComplexConjugate

/-- Paper: e:scalar. The actual continuous character of an integral
frequency row on the original full letter torus. -/
def torusPhase {d : ℕ} (k : Fin d → ℤ) : C((Fin d → FrequencyCircle), ℂ) where
  toFun z := ∏ i, fourier (k i) (z i)
  continuous_toFun := continuous_finsetProd Finset.univ
    (fun i _ => (fourier (k i)).continuous.comp (continuous_apply i))

/-- Paper: e:scalar. Every integral-frequency torus character has
modulus one at every point of the actual torus. -/
theorem torusPhase_norm {d : ℕ} (k : Fin d → ℤ) (z : Fin d → FrequencyCircle) :
    ‖torusPhase k z‖ = 1 := by
  change ‖∏ i, fourier (k i) (z i)‖ = 1
  rw [norm_prod]
  have hn (i : Fin d) : ‖fourier (k i) (z i)‖ = 1 := Circle.norm_coe _
  simp only [hn, Finset.prod_const_one]

/-- Paper: e:scalar. Multiplication by a conjugate character subtracts
the original integral frequency rows exactly. -/
theorem torusPhase_mul_conj {d : ℕ} (k l : Fin d → ℤ)
    (z : Fin d → FrequencyCircle) :
    torusPhase k z * conj (torusPhase l z) = torusPhase (k - l) z := by
  change (∏ i, fourier (k i) (z i)) * conj (∏ i, fourier (l i) (z i)) =
    ∏ i, fourier ((k - l) i) (z i)
  simp only [map_prod, ← Finset.prod_mul_distrib, ← fourier_neg,
    ← fourier_add, Pi.sub_apply, sub_eq_add_neg]

/-- Paper: e:scalar. The zero row is the only integral character with
nonzero integral for the actual product probability Haar measure. -/
theorem integral_torusPhase {d : ℕ} (k : Fin d → ℤ) :
    (∫ z, torusPhase k z ∂letterTorusHaar d) = if k = 0 then 1 else 0 := by
  change (∫ z, ∏ i, fourier (k i) (z i)
    ∂Measure.pi (fun _ : Fin d => circleHaar)) = if k = 0 then 1 else 0
  rw [integral_fintype_prod_eq_prod]
  simp_rw [integral_fourier_circleHaar]
  by_cases hk : k = 0
  · simp [hk]
  · rw [if_neg hk]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- Paper: e:scalar. Distinct integral rows are exactly orthogonal for
the original full-torus probability Haar measure. -/
theorem torusPhase_orthogonality {d : ℕ} (k l : Fin d → ℤ) :
    (∫ z, torusPhase k z * conj (torusPhase l z) ∂letterTorusHaar d) =
      if k = l then 1 else 0 := by
  simp_rw [torusPhase_mul_conj]
  simp only [integral_torusPhase, sub_eq_zero]

/-- Paper: e:scalar. For any fixed finite set of distinct integral
frequency rows, the original nonnegative mass bounds produce a nonzero
fixed trigonometric polynomial of the original continuous transfer
operator. The orthogonality, coefficient bounds and compactness are all
proved for the actual letter-torus Haar measure. -/
theorem torus_polynomial_positive_fixed_point {d : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (k : ι → Fin d → ℤ) (hk : Function.Injective k)
    (T : C((Fin d → FrequencyCircle), ℂ) →L[ℝ] C((Fin d → FrequencyCircle), ℂ))
    (h₀ : C((Fin d → FrequencyCircle), ℂ))
    (δ C : ℝ) (hδ : 0 < δ) (hC : 0 ≤ C)
    (horbit : ∀ n : ℕ, ∃ c : ι → ℂ,
      (T : C((Fin d → FrequencyCircle), ℂ) → C((Fin d → FrequencyCircle), ℂ))^[n] h₀ =
        finitePhaseSynthesis (fun i => torusPhase (k i)) c)
    (hmass : ∀ n : ℕ,
      (T : C((Fin d → FrequencyCircle), ℂ) → C((Fin d → FrequencyCircle), ℂ))^[n] h₀ ∈
        positivePhaseMassSlice (letterTorusHaar d) δ C) :
    ∃ h : C((Fin d → FrequencyCircle), ℂ), T h = h ∧ h ≠ 0 ∧
      h ∈ positivePhaseMassSlice (letterTorusHaar d) δ C ∧
      ∃ c : ι → ℂ, h = finitePhaseSynthesis (fun i => torusPhase (k i)) c := by
  apply finitePhase_positive_transfer_fixed_point (letterTorusHaar d)
    (fun i => torusPhase (k i)) ?_ ?_ T h₀ δ C hδ hC horbit hmass
  · intro i j
    simpa only [hk.eq_iff] using torusPhase_orthogonality (k j) (k i)
  · exact fun i z => torusPhase_norm (k i) z

end GelfondSarnak.Spectral
