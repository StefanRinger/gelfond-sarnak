import GelfondSarnak.Automata.OffsetMoments

/-!
# Pointwise entry separation before averaging offsets

The entry error is separated before any offset expectation. The event
and all original marginal inequalities remain unchanged throughout.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical MeasureTheory
open scoped BigOperators

/-- The explicit automaton moment majorant is nonnegative. -/
theorem automataOffsetMomentMajorant_nonneg {s R Q m : ℕ}
    (hR : 0 < R) (j₀ : Fin s) (bad : Fin s → Finset (Fin R))
    (D : Fin s → Fin Q) (g : ℝ) :
    0 ≤ automataOffsetMomentMajorant (m := m) hR j₀ bad D g := by
  unfold automataOffsetMomentMajorant
  positivity

/-- Paper: b:finite-window. A pointwise entry error and the actual
one-offset exponential majorant give the original-event estimate. The
marginal law is never conditioned on successful entry into minimum rank. -/
theorem integral_window_of_pointwise_majorant {Ω : Type*} [MeasurableSpace Ω]
    {s R Q m : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Set Ω)
    (hR : 0 < R) (hQ : 0 < Q) (hdiv : R ^ m ∣ Q)
    (j₀ : Fin s) (bad : Fin s → Finset (Fin R)) (D : Ω → Fin s → Fin Q)
    (hD : ∀ j, j ≠ j₀ → Measurable (fun x => D x j))
    (C : ℝ) (hC : 1 ≤ C)
    (hbound : ∀ j, j ≠ j₀ → OriginalMarginalBound μ E (fun x => D x j) C)
    (g : ℝ) (hg : 0 ≤ g) (hsg : (s : ℝ) * g ≤ 1)
    (hbad : ∀ j, j ≠ j₀ → ((bad j).card : ℝ) / (R : ℝ) ≤ 1 / (8 * (s : ℝ)))
    (entryError : ℝ) (hentry : 0 ≤ entryError) (A : Ω → ℝ)
    (hA : ∀ x, 0 ≤ A x)
    (hpoint : ∀ x, A x ≤ entryError +
      automataOffsetMomentMajorant (m := m) hR j₀ bad (D x) g) :
    (∫ x in E, A x ∂μ) ≤ entryError + C * Real.exp (-3 * g * (m : ℝ) / 8) := by
  have hInt := integrable_automataOffsetMomentMajorant (m := m)
    (μ.restrict E) hR j₀ bad D hD g
  have hconst : Integrable (fun _ : Ω => entryError) (μ.restrict E) := integrable_const _
  have hmajor := integral_automataOffsetMomentMajorant_le (m := m) μ E
    hR hQ hdiv j₀ bad D hD C hC hbound g hg hsg hbad
  calc
    (∫ x in E, A x ∂μ) ≤
        ∫ x in E, entryError + automataOffsetMomentMajorant (m := m) hR j₀ bad (D x) g ∂μ :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall hA)
        (hconst.add hInt) (Filter.Eventually.of_forall hpoint)
    _ = μ.real E * entryError +
        ∫ x in E, automataOffsetMomentMajorant (m := m) hR j₀ bad (D x) g ∂μ := by
      rw [integral_add hconst hInt, setIntegral_const, smul_eq_mul]
    _ ≤ _ := add_le_add (by nlinarith [show μ.real E ≤ 1 from measureReal_le_one]) hmajor

end
end GelfondSarnak.Automata
