import GelfondSarnak.Spectral.ScalarTransferBridge

/-!
# The actual positive polynomial fixed point in scalar strictness

The original weighted second-moment bound, the failed logarithmic gap,
finite original polynomial supports, and summable inverse matrix powers
produce a nonzero positive polynomial fixed point of the actual matrix
transfer. The operator, common finite orbit support, positive mass and
compact convex set are all constructed in the preceding modules.

Logarithmic integrability and almost everywhere positivity are still
explicit hypotheses here. The multivariate polynomial logarithm theorem
and the exposed-vertex contradiction remain separate steps towards the
full scalar strictness lemma.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory
open scoped BigOperators Topology

/-- Paper: e:scalar, the positive polynomial fixed-point step.
The actual original second-moment bound and failure of the logarithmic
gap produce a nonzero positive polynomial fixed point of the constructed
squared-modulus matrix transfer, in one common original frequency family. -/
theorem actual_scalar_polynomial_fixed_point {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℤ) (hdet : M.det ≠ 0)
    (L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (hInv : ∀ k, L (realFrequency (integerFrequencyPullback M k)) = realFrequency k)
    (hSum : Summable (fun n : ℕ => ‖L ^ n‖))
    (D : C((Fin d → FrequencyCircle), ℂ)) (h₀ : C((Fin d → FrequencyCircle), ℝ))
    (S₀ S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (hQ : complexSquaredNorm D = ∑ a ∈ S, c a • torusPhase a)
    (hstart : ∀ k, torusFourierCoeff
      (Complex.ofRealCLM.compLeftContinuous ℝ (Fin d → FrequencyCircle) h₀) k ≠ 0 → k ∈ S₀)
    (hh₀nonneg : ∀ x, 0 ≤ h₀ x)
    (hD : ∀ᵐ x ∂letterTorusHaar d, D x ≠ 0)
    (hh₀ : ∀ᵐ x ∂letterTorusHaar d, 0 < h₀ x)
    (hlogD : Integrable (fun x => Real.log ‖D x‖) (letterTorusHaar d))
    (hlog₀ : Integrable (fun x => Real.log (h₀ x)) (letterTorusHaar d))
    (growth : ℝ) (hgrowth : 1 < growth) (C : ℝ)
    (hbound : ∀ n : ℕ, 1 ≤ n →
      (∫ x, scalarOrbitWeight (integerTorusHom M) D h₀ n x ∂letterTorusHaar d) ≤
        C * growth ^ n)
    (hnogap : Real.log growth ≤ 2 * ∫ x, Real.log ‖D x‖ ∂letterTorusHaar d) :
    ∃ Γ : Finset (Fin d → ℤ), ∃ h : C((Fin d → FrequencyCircle), ℂ),
      polynomialMatrixTransfer M hdet growth (complexSquaredNorm D) h = h ∧ h ≠ 0 ∧
      h ∈ positivePhaseMassSlice (letterTorusHaar d)
        (Real.exp (∫ x, Real.log (h₀ x) ∂letterTorusHaar d))
        (max C (∫ x, h₀ x ∂letterTorusHaar d)) ∧
      ∃ a : Γ → ℂ, h = finitePhaseSynthesis (fun k : Γ => torusPhase (k : Fin d → ℤ)) a := by
  classical
  let E := Complex.ofRealCLM.compLeftContinuous ℝ (Fin d → FrequencyCircle)
  let T := polynomialMatrixTransfer M hdet growth (complexSquaredNorm D)
  let δ := Real.exp (∫ x, Real.log (h₀ x) ∂letterTorusHaar d)
  let C' := max C (∫ x, h₀ x ∂letterTorusHaar d)
  have hgrowth₀ : 0 < growth := lt_trans zero_lt_one hgrowth
  have hδ : 0 < δ := Real.exp_pos _
  have hC' : 0 ≤ C' :=
    (integral_nonneg hh₀nonneg).trans (le_max_right _ _)
  obtain ⟨_, hlower⟩ := normalizedScalarMass_lower_bound (letterTorusHaar d)
    (integerTorusHom M) D h₀ (integerTorusHom_measurePreserving M hdet)
    (continuous_integerTorusHom M) D.continuous h₀.continuous
    hD hh₀ hlogD hlog₀ growth hgrowth₀ hnogap
  obtain ⟨Γ, hcommon⟩ := polynomialMatrixTransfer_common_finite_support
    M hdet L hInv hSum growth (complexSquaredNorm D) (E h₀) S₀ S c hQ hstart
  have horbit : ∀ n : ℕ, ∃ a : Γ → ℂ,
      (T : C((Fin d → FrequencyCircle), ℂ) → C((Fin d → FrequencyCircle), ℂ))^[n]
        (E h₀) = finitePhaseSynthesis (fun k : Γ => torusPhase (k : Fin d → ℤ)) a := by
    intro n
    refine ⟨fun k => torusFourierCoeff
      ((T : C((Fin d → FrequencyCircle), ℂ) → C((Fin d → FrequencyCircle), ℂ))^[n]
        (E h₀)) k, ?_⟩
    change (T : C((Fin d → FrequencyCircle), ℂ) → C((Fin d → FrequencyCircle), ℂ))^[n]
      (E h₀) = ∑ k : Γ, torusFourierCoeff
        ((T : C((Fin d → FrequencyCircle), ℂ) → C((Fin d → FrequencyCircle), ℂ))^[n]
          (E h₀)) k • torusPhase (k : Fin d → ℤ)
    exact (hcommon n).trans (Finset.sum_coe_sort Γ
      (fun k => torusFourierCoeff
        ((T : C((Fin d → FrequencyCircle), ℂ) → C((Fin d → FrequencyCircle), ℂ))^[n]
          (E h₀)) k • torusPhase k)).symm
  have hmass : ∀ n : ℕ,
      (T : C((Fin d → FrequencyCircle), ℂ) → C((Fin d → FrequencyCircle), ℂ))^[n]
        (E h₀) ∈ positivePhaseMassSlice (letterTorusHaar d) δ C' := by
    intro n
    refine ⟨polynomialMatrixTransfer_squaredNorm_nonneg M hdet growth hgrowth₀ D h₀ hh₀nonneg n,
      ?_, ?_⟩
    · change δ ≤ ∫ x, (((polynomialMatrixTransfer M hdet growth (complexSquaredNorm D) :
        C((Fin d → FrequencyCircle), ℂ) → C((Fin d → FrequencyCircle), ℂ))^[n]
          (E h₀)) x).re ∂letterTorusHaar d
      rw [polynomialMatrixTransfer_squaredNorm_mass]
      exact hlower n
    · change (∫ x, (((polynomialMatrixTransfer M hdet growth (complexSquaredNorm D) :
        C((Fin d → FrequencyCircle), ℂ) → C((Fin d → FrequencyCircle), ℂ))^[n]
          (E h₀)) x).re ∂letterTorusHaar d) ≤ C'
      rw [polynomialMatrixTransfer_squaredNorm_mass]
      by_cases hn : n = 0
      · subst n
        simpa [scalarOrbitWeight, C'] using
          (le_max_right C (∫ x, h₀ x ∂letterTorusHaar d))
      · have hp : growth ^ n ≠ 0 := (pow_pos hgrowth₀ n).ne'
        calc
          (growth ^ n)⁻¹ * (∫ x, scalarOrbitWeight (integerTorusHom M) D h₀ n x
              ∂letterTorusHaar d) ≤ (growth ^ n)⁻¹ * (C * growth ^ n) :=
            mul_le_mul_of_nonneg_left (hbound n (by omega))
              (inv_nonneg.mpr (pow_nonneg hgrowth₀.le n))
          _ = C := by rw [mul_left_comm, inv_mul_cancel₀ hp, mul_one]
          _ ≤ C' := le_max_left _ _
  obtain ⟨h, hfixed, hne, hslice, hcoeff⟩ := torus_polynomial_positive_fixed_point
    (fun k : Γ => (k : Fin d → ℤ)) Subtype.val_injective T (E h₀) δ C' hδ hC' horbit hmass
  exact ⟨Γ, h, hfixed, hne, hslice, hcoeff⟩

end GelfondSarnak.Spectral
