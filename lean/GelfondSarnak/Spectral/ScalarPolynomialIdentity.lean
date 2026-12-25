import GelfondSarnak.Spectral.ScalarPolynomialLogInputs

/-!
# The original scalar polynomial identity without logarithmic assumptions

The full multivariate polynomial theorem supplies the logarithmic inputs
for the actual positive fixed point. Its real part is identified with
the original complex polynomial, and the proved strict Jensen equality
case yields the everywhere identity used by the exposed-vertex argument.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory
open scoped BigOperators

/-- Paper: e:scalar-equality. A nonzero nonnegative real-valued
polynomial fixed point of the actual matrix transfer satisfies the
original everywhere polynomial identity if the logarithmic gap fails.
All logarithmic integrability and zero-set premises are discharged. -/
theorem scalar_polynomial_fixed_point_identity {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℤ) (hdet : M.det ≠ 0)
    (D : C((Fin d → FrequencyCircle), ℂ))
    (hDfinite : (Function.support (torusFourierCoeff D)).Finite) (hDne : D ≠ 0)
    (growth : ℝ) (hgrowth : 0 < growth)
    (h : C((Fin d → FrequencyCircle), ℂ))
    (hreal : ∀ x, (h x).im = 0) (hnonneg : ∀ x, 0 ≤ (h x).re)
    (hne : h ≠ 0) (hfinite : (Function.support (torusFourierCoeff h)).Finite)
    (hfixed : polynomialMatrixTransfer M hdet growth (complexSquaredNorm D) h = h)
    (hnogap : Real.log growth ≤ 2 * ∫ x, Real.log ‖D x‖ ∂letterTorusHaar d) :
    ∀ x, complexSquaredNorm D x * h x = (growth : ℂ) * h (integerTorusHom M x) := by
  let E := Complex.ofRealCLM.compLeftContinuous ℝ (Fin d → FrequencyCircle)
  let r : C((Fin d → FrequencyCircle), ℝ) := ⟨fun x => (h x).re, Complex.continuous_re.comp h.continuous⟩
  have hEr : E r = h := by
    ext x
    apply Complex.ext
    · rfl
    · change 0 = (h x).im
      exact (hreal x).symm
  have hrne : r ≠ 0 := by
    intro hz
    apply hne
    rw [← hEr, hz, map_zero]
  have hrfinite : (Function.support (torusFourierCoeff (E r))).Finite := by
    rw [hEr]
    exact hfinite
  have hrnonneg : ∀ x, 0 ≤ r x := hnonneg
  obtain ⟨hlogD, hDae⟩ := torus_log_data_of_finite_fourier_support D hDfinite hDne
  obtain ⟨hlogr, hrae⟩ := nonnegative_torus_polynomial_log_data r hrfinite hrnonneg hrne
  have hfixE : E (scalarIntegerTorusTransfer M hdet growth D r) = E r := by
    calc
      E (scalarIntegerTorusTransfer M hdet growth D r) =
          polynomialMatrixTransfer M hdet growth (complexSquaredNorm D) (E r) :=
        (polynomialMatrixTransfer_squaredNorm_ofReal M hdet growth D r).symm
      _ = polynomialMatrixTransfer M hdet growth (complexSquaredNorm D) h := by rw [hEr]
      _ = h := hfixed
      _ = E r := hEr.symm
  have hfixr : scalarIntegerTorusTransfer M hdet growth D r = r := by
    ext x
    have hx := congrArg (fun f : C((Fin d → FrequencyCircle), ℂ) => (f x).re) hfixE
    simpa [E] using hx
  letI : Fintype (integerTorusHom M).ker := (finite_integerTorusHom_ker M hdet).fintype
  letI : Measure.IsAddHaarMeasure circleHaar := by unfold circleHaar; infer_instance
  letI : Measure.IsAddHaarMeasure (letterTorusHaar d) := by
    unfold letterTorusHaar
    infer_instance
  have hid := scalarKernelTransfer_identity_of_no_log_gap
    (integerTorusHom M) (continuous_integerTorusHom M) (surjective_integerTorusHom M hdet)
    (letterTorusHaar d) D r hDae hrae hlogD hlogr growth hgrowth hfixr hnogap
  intro x
  have hc := congrArg (fun t : ℝ => (t : ℂ)) (hid x)
  change ((‖D x‖ ^ 2 : ℝ) : ℂ) * h x = _
  rw [← hEr]
  change ((‖D x‖ ^ 2 : ℝ) : ℂ) * (r x : ℂ) =
    (growth : ℂ) * (r (integerTorusHom M x) : ℂ)
  simpa only [Complex.ofReal_mul] using hc

/-- Paper: e:scalar and e:scalar-equality. The original weighted
second-moment bound and failure of strictness produce a genuine nonzero
finite polynomial satisfying the original everywhere identity. The
transfer, common orbit support, positive fixed point, logarithms and
almost-everywhere positivity are all constructed or proved. -/
theorem actual_scalar_polynomial_identity_of_no_gap {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℤ) (hdet : M.det ≠ 0)
    (L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (hInv : ∀ k, L (realFrequency (integerFrequencyPullback M k)) = realFrequency k)
    (hSum : Summable (fun n : ℕ => ‖L ^ n‖))
    (D : C((Fin d → FrequencyCircle), ℂ)) (h₀ : C((Fin d → FrequencyCircle), ℝ))
    (hDfinite : (Function.support (torusFourierCoeff D)).Finite) (hDne : D ≠ 0)
    (S₀ S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (hQ : complexSquaredNorm D = ∑ a ∈ S, c a • torusPhase a)
    (hstart : ∀ k, torusFourierCoeff
      (Complex.ofRealCLM.compLeftContinuous ℝ (Fin d → FrequencyCircle) h₀) k ≠ 0 → k ∈ S₀)
    (hh₀nonneg : ∀ x, 0 ≤ h₀ x) (hh₀ne : h₀ ≠ 0)
    (growth : ℝ) (hgrowth : 1 < growth) (C : ℝ)
    (hbound : ∀ n : ℕ, 1 ≤ n →
      (∫ x, scalarOrbitWeight (integerTorusHom M) D h₀ n x ∂letterTorusHaar d) ≤
        C * growth ^ n)
    (hnogap : Real.log growth ≤ 2 * ∫ x, Real.log ‖D x‖ ∂letterTorusHaar d) :
    ∃ h : C((Fin d → FrequencyCircle), ℂ), h ≠ 0 ∧
      (Function.support (torusFourierCoeff h)).Finite ∧
      ∀ x, complexSquaredNorm D x * h x = (growth : ℂ) * h (integerTorusHom M x) := by
  have hh₀finite : (Function.support (torusFourierCoeff
      (Complex.ofRealCLM.compLeftContinuous ℝ (Fin d → FrequencyCircle) h₀))).Finite :=
    S₀.finite_toSet.subset (fun k hk => hstart k hk)
  obtain ⟨hlogD, hDae⟩ := torus_log_data_of_finite_fourier_support D hDfinite hDne
  obtain ⟨hlog₀, hh₀ae⟩ := nonnegative_torus_polynomial_log_data h₀ hh₀finite hh₀nonneg hh₀ne
  obtain ⟨Γ, h, hfixed, hne, hslice, a, ha⟩ := actual_scalar_polynomial_fixed_point
    M hdet L hInv hSum D h₀ S₀ S c hQ hstart hh₀nonneg hDae hh₀ae hlogD hlog₀
    growth hgrowth C hbound hnogap
  have hf : (Function.support (torusFourierCoeff h)).Finite := by
    rw [ha]
    exact torus_synthesis_fourierSupport_finite Γ a
  refine ⟨h, hne, hf, ?_⟩
  exact scalar_polynomial_fixed_point_identity M hdet D hDfinite hDne growth
    (lt_trans zero_lt_one hgrowth) h (fun x => (hslice.1 x).1)
    (fun x => (hslice.1 x).2) hne hf hfixed hnogap

end GelfondSarnak.Spectral
