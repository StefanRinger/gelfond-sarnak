module

public import GelfondSarnak.Local.FiniteArcMarginals

@[expose] public section

/-! # One original marginal constant for zero and nonzero cube patterns -/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Local
open MeasureTheory

/-- A fixed constant for all original retained-offset arc laws. -/
def originalOffsetArcConstant (B M : ℝ) : ℝ := B + 5 * M

/-- Paper: b:sp-base. At the original radix scale, the substitution
and affine drawing errors are both smaller than the marginal tolerance. -/
theorem inverse_four_le_inverse_three {Q : ℝ} (hQ : 1 ≤ Q) :
    (Q ^ 4)⁻¹ ≤ (Q ^ 3)⁻¹ := by
  have hQpos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  simpa only [one_div] using one_div_le_one_div_of_le (pow_pos hQpos 3)
    (pow_le_pow_right₀ hQ (by decide : 3 ≤ 4))

/-- Paper: b:sp-base. Undoing substitutions in the zero pattern
retains a fixed unconditional marginal constant. -/
theorem zero_pattern_arc_budget {Q B M length : ℝ} (hQ : 1 ≤ Q)
    (hM : 0 ≤ M) (hlen : 0 ≤ length) :
    B * (length + (Q ^ 3)⁻¹) + M * (Q ^ 4)⁻¹ ≤
      originalOffsetArcConstant B M * (length + (Q ^ 3)⁻¹) := by
  have hsmall := inverse_four_le_inverse_three hQ
  have hnonneg : 0 ≤ (Q ^ 3)⁻¹ := by positivity
  unfold originalOffsetArcConstant
  nlinarith [mul_nonneg hM hlen, mul_nonneg hM hnonneg,
    mul_le_mul_of_nonneg_left hsmall hM]

/-- Paper: b:sp-base. Every nonzero pattern, including the affine
special case, uses the same fixed constant as the zero pattern. -/
theorem nonzero_pattern_arc_budget {Q B M length : ℝ} (hQ : 1 ≤ Q)
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hlen : 0 ≤ length) :
    M * (length + 5 * (Q ^ 4)⁻¹) ≤
      originalOffsetArcConstant B M * (length + (Q ^ 3)⁻¹) := by
  have hsmall := inverse_four_le_inverse_three hQ
  have hnonneg : 0 ≤ (Q ^ 3)⁻¹ := by positivity
  unfold originalOffsetArcConstant
  nlinarith [mul_nonneg hM hlen, mul_nonneg hB hlen,
    mul_nonneg hB hnonneg, mul_le_mul_of_nonneg_left hsmall hM]

/-- Paper: b:lem-randomoffsets and b:sp-base. Original zero-pattern
or nonzero-pattern arc bounds give all required residue marginals under
the unchanged finite measure and an arbitrary good-event restriction. -/
theorem original_marginal_of_pattern_arc_bounds {Ω : Type*} [MeasurableSpace Ω]
    {s Q : ℕ} (μ : Measure Ω) [IsFiniteMeasure μ] (E : Set Ω)
    (hQ : 0 < Q) (c : Ω → Fin s → ℝ) (j : Fin s)
    (B M : ℝ) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hArc : ∀ I : CircleArc,
      μ.real (E ∩ {x | I.contains (c x j)}) ≤
        B * (I.length + ((Q : ℝ) ^ 3)⁻¹) + M * ((Q : ℝ) ^ 4)⁻¹ ∨
      μ.real (E ∩ {x | I.contains (c x j)}) ≤
        M * (I.length + 5 * ((Q : ℝ) ^ 4)⁻¹)) :
    OriginalMarginalBound μ E (fun x => windowResiduesModulo hQ Q (c x) j)
      (2 * originalOffsetArcConstant B M) := by
  apply originalMarginalBound_of_finite_arcBound μ E hQ (dvd_refl Q) c j
    (originalOffsetArcConstant B M) (by unfold originalOffsetArcConstant; positivity)
  intro I
  have hQreal : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have h := hArc I
  simp only [Nat.div_self hQ, Nat.cast_one, one_mul, one_div]
  rcases h with hz | hn
  · exact hz.trans (zero_pattern_arc_budget hQreal hM I.length_nonneg)
  · exact hn.trans (nonzero_pattern_arc_budget hQreal hB hM I.length_nonneg)

end GelfondSarnak.Local
