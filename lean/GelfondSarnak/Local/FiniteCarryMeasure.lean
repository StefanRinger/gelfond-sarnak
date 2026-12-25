module

public import GelfondSarnak.Carry.HaarModels

@[expose] public section

/-! # Carry contraction under bounded original data measures -/

set_option autoImplicit false
noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators

namespace GelfondSarnak.Local

/-- Normalizing the entire original measure preserves its event-fiber bounds.
No conditioning on the event or on another offset is involved. -/
theorem normalized_original_marginal {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] [NeZero μ] (E : Set Ω) {R : ℕ}
    (D : Ω → Fin R) (C : ℝ) (h : OriginalMarginalBound μ E D C) :
    OriginalMarginalBound ((μ univ)⁻¹ • μ) E D (max 1 (C / μ.real univ)) := by
  intro d
  rw [measureReal_ennreal_smul_apply, ENNReal.toReal_inv]
  have hM : 0 < μ.real univ := measureReal_univ_pos
  calc
    (μ.real univ)⁻¹ * μ.real (E ∩ D ⁻¹' {d}) ≤ (μ.real univ)⁻¹ * (C / (R : ℝ)) :=
      mul_le_mul_of_nonneg_left (h d) (inv_nonneg.mpr hM.le)
    _ = (C / μ.real univ) / (R : ℝ) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg R)

/-- A positive global normalization recovers the larger of the total mass and fiber constant. -/
theorem mass_mul_normalized_constant {M C : ℝ} (hM : 0 < M) :
    M * max 1 (C / M) = max M C := by
  by_cases h : C ≤ M
  · have hc : C / M ≤ 1 := (div_le_iff₀ hM).mpr (by simpa using h)
    rw [max_eq_left hc, max_eq_left h, mul_one]
  · have hc : 1 ≤ C / M := (le_div_iff₀ hM).mpr (by simpa using (le_of_not_ge h))
    rw [max_eq_right hc, max_eq_right (le_of_not_ge h)]
    field_simp

/-- Paper: lower elimination in b:local-window.
The proved carry estimate applies to every finite original data measure, even
the zero measure. The exact coefficient is the larger of its total mass and
the original marginal constant. -/
theorem randomOffsetPowerSaving_finiteMeasure {Ω : Type*} [MeasurableSpace Ω]
    {n s q Q : ℕ} (μ : Measure Ω) [IsFiniteMeasure μ] (E : Set Ω)
    (hq : 2 ≤ q) (hQ : 0 < Q) (k : ℕ) (hQ₀Q : q ^ k ∣ Q)
    (w : Fin s → ℕ → ℝ) (hw : ∀ j, w j 0 = 0) (j₀ : Fin s)
    (hactive : 0 < carryDefect q (w j₀))
    (c : Ω → Fin s → ℝ) (hc : ∀ j, Measurable (fun x => c x j))
    (hc₀ : ∀ x, c x j₀ = 0) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ j, j ≠ j₀ → OriginalMarginalBound μ E
      (fun x => windowResiduesModulo (pow_pos (by omega : 0 < q) k) Q (c x) j) C) :
    (∫ x in E, haarWindowCorrelation (volume : Measure UnitAddCircle)
      (AddMonoidHom.id UnitAddCircle) q Q w (c x) n ∂μ) ≤
        max (μ.real univ) C * Real.exp (3 * carryRate (n + 1) s q (w j₀) / 8) *
          ((q : ℝ) ^ k) ^ (-carrySavingExponent (n + 1) s q (w j₀)) := by
  by_cases hμ : μ = 0
  · subst μ
    simp only [Measure.restrict_zero, integral_zero_measure, measureReal_zero_apply, max_eq_right hC]
    positivity
  · letI : NeZero μ := ⟨hμ⟩
    let M := μ.real univ
    have hM : 0 < M := measureReal_univ_pos
    let ν : Measure Ω := (μ univ)⁻¹ • μ
    letI : IsProbabilityMeasure ν := ⟨by
      change ((μ univ)⁻¹ • μ) univ = 1
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.inv_mul_cancel (NeZero.ne (μ univ)) (by finiteness)⟩
    let C' := max 1 (C / M)
    have hνbound : ∀ j, j ≠ j₀ → OriginalMarginalBound ν E
        (fun x => windowResiduesModulo (pow_pos (by omega : 0 < q) k) Q (c x) j) C' := by
      intro j hj
      exact normalized_original_marginal μ E _ C (hbound j hj)
    have h := (randomOffsetPowerSaving_circle (n := n) ν E hq hQ k hQ₀Q w hw j₀ hactive c hc hc₀
      C' (le_max_left _ _) hνbound).2
    simp only [ν, Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul] at h
    have hh := mul_le_mul_of_nonneg_left h hM.le
    have hCM : M * C' = max M C := mass_mul_normalized_constant hM
    calc
      _ = M * (M⁻¹ * ∫ x in E, haarWindowCorrelation (volume : Measure UnitAddCircle)
          (AddMonoidHom.id UnitAddCircle) q Q w (c x) n ∂μ) := by rw [← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul]
      _ ≤ M * (C' * Real.exp (3 * carryRate (n + 1) s q (w j₀) / 8) *
          ((q : ℝ) ^ k) ^ (-carrySavingExponent (n + 1) s q (w j₀))) := hh
      _ = _ := by rw [← mul_assoc, ← mul_assoc, hCM]

end GelfondSarnak.Local
