import GelfondSarnak.Carry.Averaging

/-!
# Offset averaging for different automata and arbitrary bad block sets

This adapts the marginal argument of the local theorem (`Local/`) to the shape
needed for automata: every foreign offset has its own exceptional set.
Only original one-offset marginals are used, including the original event.
No independence between distinct offsets or conditioning on entry success
is assumed.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical MeasureTheory
open scoped BigOperators

/-- The distinguished offset contributes zero failed upper blocks. -/
def automataForeignFailureCount {s R m : ℕ} (j₀ : Fin s)
    (bad : Fin s → Finset (Fin R)) (d : Fin m → Fin s → Fin R) (j : Fin s) : ℕ :=
  if j = j₀ then 0 else blockFailureCount (bad j) (fun h => d h j)

/-- Paper: b:finite-window, the explicit average of original one-offset moments. -/
def automataOffsetMomentMajorant {s R Q m : ℕ} (hR : 0 < R)
    (j₀ : Fin s) (bad : Fin s → Finset (Fin R)) (D : Fin s → Fin Q) (g : ℝ) : ℝ :=
  Real.exp (-g * (m : ℝ) / 2) *
    ((∑ j : Fin s, Real.exp ((s : ℝ) * g / 2 *
      automataForeignFailureCount j₀ bad
        (fun h j => radixPrefix hR m (D j) h) j)) / (s : ℝ))

theorem integrable_automataOffsetMomentMajorant {Ω : Type*} [MeasurableSpace Ω]
    {s R Q m : ℕ} (μ : Measure Ω) [IsFiniteMeasure μ]
    (hR : 0 < R) (j₀ : Fin s) (bad : Fin s → Finset (Fin R)) (D : Ω → Fin s → Fin Q)
    (hD : ∀ j, j ≠ j₀ → Measurable (fun x => D x j)) (g : ℝ) :
    Integrable (fun x => automataOffsetMomentMajorant (m := m) hR j₀ bad (D x) g) μ := by
  apply Integrable.const_mul
  apply Integrable.div_const
  apply integrable_finsetSum
  intro j _
  by_cases hj : j = j₀
  · simp only [automataForeignFailureCount, hj, ite_true, Nat.cast_zero, mul_zero, Real.exp_zero]
    exact integrable_const 1
  · simpa only [automataForeignFailureCount, hj, ite_false] using
      integrable_finite_marginal μ (fun x => D x j) (hD j hj)
        (fun d => Real.exp ((s : ℝ) * g / 2 *
          blockFailureCount (bad j) (radixPrefix hR m d)))

/-- Paper: b:finite-window, the original offset marginals imply the exponential block decay. -/
theorem integral_automataOffsetMomentMajorant_le {Ω : Type*} [MeasurableSpace Ω]
    {s R Q m : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Set Ω)
    (hR : 0 < R) (hQ : 0 < Q) (hdiv : R ^ m ∣ Q)
    (j₀ : Fin s) (bad : Fin s → Finset (Fin R)) (D : Ω → Fin s → Fin Q)
    (hD : ∀ j, j ≠ j₀ → Measurable (fun x => D x j))
    (C : ℝ) (hC : 1 ≤ C)
    (hbound : ∀ j, j ≠ j₀ → OriginalMarginalBound μ E (fun x => D x j) C)
    (g : ℝ) (hg : 0 ≤ g) (hsg : (s : ℝ) * g ≤ 1)
    (hbad : ∀ j, j ≠ j₀ → ((bad j).card : ℝ) / (R : ℝ) ≤
      1 / (8 * (s : ℝ))) :
    (∫ x in E, automataOffsetMomentMajorant (m := m) hR j₀ bad (D x) g ∂μ) ≤
      C * Real.exp (-3 * g * (m : ℝ) / 8) := by
  have hs : 0 < s := Nat.zero_lt_of_lt j₀.isLt
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  let F (j : Fin s) (x : Ω) : ℝ := Real.exp ((s : ℝ) * g / 2 *
    automataForeignFailureCount j₀ bad
      (fun h j => radixPrefix hR m (D x j) h) j)
  have hFi (j : Fin s) : Integrable (F j) (μ.restrict E) := by
    by_cases hj : j = j₀
    · simp only [F, automataForeignFailureCount, hj, ite_true, Nat.cast_zero, mul_zero, Real.exp_zero]
      exact integrable_const 1
    · simpa only [F, automataForeignFailureCount, hj, ite_false] using
        integrable_finite_marginal (μ.restrict E) (fun x => D x j) (hD j hj)
          (fun d => Real.exp ((s : ℝ) * g / 2 *
            blockFailureCount (bad j) (radixPrefix hR m d)))
  have hmoment (j : Fin s) : (∫ x in E, F j x ∂μ) ≤ C * Real.exp (g * (m : ℝ) / 8) := by
    by_cases hj : j = j₀
    · have hmeasure : μ.real E ≤ 1 := measureReal_le_one
      have hexp : 1 ≤ Real.exp (g * (m : ℝ) / 8) := Real.one_le_exp_iff.2 (by positivity)
      have hprod : 1 ≤ C * Real.exp (g * (m : ℝ) / 8) := by nlinarith
      simpa only [F, automataForeignFailureCount, hj, ite_true, Nat.cast_zero, mul_zero, Real.exp_zero,
        setIntegral_const, smul_eq_mul, mul_one] using hmeasure.trans hprod
    · simpa only [F, automataForeignFailureCount, hj, ite_false] using
        original_marginal_blockFailure_moment_le μ E (fun x => D x j) (hD j hj)
          C (by linarith) (hbound j hj) hR hQ hdiv hs (bad j) g hg hsg (hbad j hj)
  calc
    (∫ x in E, automataOffsetMomentMajorant (m := m) hR j₀ bad (D x) g ∂μ) =
        Real.exp (-g * (m : ℝ) / 2) *
          ((∑ j : Fin s, ∫ x in E, F j x ∂μ) / (s : ℝ)) := by
      simp only [automataOffsetMomentMajorant]
      rw [integral_const_mul, integral_div, integral_finsetSum _ (fun j _ => hFi j)]
    _ ≤ Real.exp (-g * (m : ℝ) / 2) *
        ((∑ _j : Fin s, C * Real.exp (g * (m : ℝ) / 8)) / (s : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      apply div_le_div_of_nonneg_right _ hsR.le
      exact Finset.sum_le_sum fun j _ => hmoment j
    _ = C * Real.exp (-3 * g * (m : ℝ) / 8) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_div_cancel_left₀ _ hsR.ne']
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring

end
end GelfondSarnak.Automata
