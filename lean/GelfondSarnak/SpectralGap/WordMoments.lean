import GelfondSarnak.SpectralGap.WordMenshov

/-!
# Strict moments below order two

Paper: e:maximal-strict and eq:main-word-moment. Instead of Hölder's inequality the function is
split on the exceptional set at one height.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory

theorem woMax_rpow_integrable {S : Set (ℕ → ℂ)} (hS : ∀ c ∈ S, ∀ j, ‖c j‖ ≤ 1) (H : ℕ) {s : ℝ}
    (hs : 0 < s) : Integrable (fun t => woMax S H t ^ s) circleHaar :=
  wo_integrable ((continuous_woMax hS H).rpow_const fun _ => Or.inr hs.le)

/-- Paper: e:maximal-strict. -/
theorem wo_moments {S : Set (ℕ → ℂ)} (hS : ∀ c ∈ S, ∀ j, ‖c j‖ ≤ 1) {ε δ Ce W C₂ s : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hCe : 0 ≤ Ce) (hW : 0 ≤ W) (hC₂ : 0 ≤ C₂) (hs : 0 < s) (hs2 : s < 2)
    {H : ℕ} (hH : 1 ≤ H) {E : Set FrequencyCircle} (hE : MeasurableSet E)
    (hEb : circleHaar E ≤ ENNReal.ofReal (Ce * (H : ℝ) ^ (-δ)))
    (hpt : ∀ t ∉ E, woMax S H t ≤ W * (H : ℝ) ^ (1 / 2 - ε))
    (h2 : (∫ t, woMax S H t ^ 2 ∂circleHaar) ≤ C₂ * (H : ℝ) ^ (1 + (1 - s / 2) * δ / 2)) :
    (∫ t, woMax S H t ^ s ∂circleHaar) ≤
      (W ^ s + Ce + C₂) * (H : ℝ) ^ (s / 2 - maximalMomentSaving ε δ s) := by
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hH0 : (0 : ℝ) < H := by linarith
  set η : ℝ := (1 - s / 2) * δ / 2 with hη
  have hη0 : 0 < η := by
    have : 0 < 1 - s / 2 := by linarith
    positivity
  set lam : ℝ := (H : ℝ) ^ ((1 + η + δ) / 2) with hlam
  have hlam0 : 0 < lam := Real.rpow_pos_of_pos hH0 _
  set A := woMax S H with hA
  have hA0 : ∀ t, 0 ≤ A t := woMax_nonneg S H
  have hAc : Continuous A := continuous_woMax hS H
  set P : ℝ := (W * (H : ℝ) ^ (1 / 2 - ε)) ^ s with hP
  have hP0 : 0 ≤ P := by positivity
  have hpoint : ∀ t, A t ^ s ≤ P + E.indicator (fun _ => lam ^ s) t + lam ^ (s - 2) * A t ^ 2 := by
    intro t
    have hc : 0 ≤ lam ^ (s - 2) * A t ^ 2 := by positivity
    by_cases ht : t ∈ E
    · rw [Set.indicator_of_mem ht]
      rcases le_or_gt (A t) lam with h | h
      · have := Real.rpow_le_rpow (hA0 t) h hs.le
        linarith
      · have hAt : 0 < A t := hlam0.trans h
        have h3 : A t ^ s = A t ^ (s - 2) * A t ^ 2 := by
          rw [← Real.rpow_natCast (A t) 2, ← Real.rpow_add hAt]
          norm_num
        have h4 : A t ^ (s - 2) ≤ lam ^ (s - 2) :=
          Real.rpow_le_rpow_of_nonpos hlam0 h.le (by linarith)
        have h5 : A t ^ s ≤ lam ^ (s - 2) * A t ^ 2 := by rw [h3]; gcongr
        have h6 : 0 ≤ lam ^ s := by positivity
        linarith
    · rw [Set.indicator_of_notMem ht]
      have := Real.rpow_le_rpow (hA0 t) (hpt t ht) hs.le
      linarith
  have hi1 : Integrable (E.indicator (fun _ => lam ^ s)) circleHaar :=
    (integrable_const _).indicator hE
  have hi2 : Integrable (fun t => lam ^ (s - 2) * A t ^ 2) circleHaar :=
    wo_integrable (continuous_const.mul (hAc.pow 2))
  have hi3 : Integrable (fun t => P + E.indicator (fun _ => lam ^ s) t) circleHaar :=
    (integrable_const _).add hi1
  have hEr : circleHaar.real E ≤ Ce * (H : ℝ) ^ (-δ) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hEb
  have hint : (∫ t, A t ^ s ∂circleHaar) ≤ P + Ce * (H : ℝ) ^ (-δ) * lam ^ s +
      lam ^ (s - 2) * (C₂ * (H : ℝ) ^ (1 + η)) := by
    refine (integral_mono (woMax_rpow_integrable hS H hs) (hi3.add hi2) hpoint).trans ?_
    rw [integral_add' hi3 hi2, integral_add (integrable_const _) hi1, integral_const_mul,
      integral_indicator_const _ hE]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    gcongr
  have hκ1 : maximalMomentSaving ε δ s ≤ s * ε := by
    unfold maximalMomentSaving
    have := min_le_left (s * ε) ((1 - s / 2) * δ)
    have : 0 < s * ε := by positivity
    linarith
  have hκ2 : maximalMomentSaving ε δ s ≤ η := by
    unfold maximalMomentSaving
    have := min_le_right (s * ε) ((1 - s / 2) * δ)
    rw [hη]; linarith
  have hmono : ∀ x : ℝ, x ≤ s / 2 - maximalMomentSaving ε δ s →
      (H : ℝ) ^ x ≤ (H : ℝ) ^ (s / 2 - maximalMomentSaving ε δ s) := fun x hx =>
    Real.rpow_le_rpow_of_exponent_le hH1 hx
  have hsη : s * η / 2 ≤ η := by nlinarith
  have x1 : (1 / 2 - ε) * s ≤ s / 2 - maximalMomentSaving ε δ s := by linarith
  have x2 : -δ + (1 + η + δ) / 2 * s ≤ s / 2 - maximalMomentSaving ε δ s := by
    have : -δ + (1 + η + δ) / 2 * s = s / 2 + s * η / 2 - 2 * η := by rw [hη]; ring
    linarith
  have x3 : (1 + η + δ) / 2 * (s - 2) + (1 + η) ≤ s / 2 - maximalMomentSaving ε δ s := by
    have : (1 + η + δ) / 2 * (s - 2) + (1 + η) = s / 2 + s * η / 2 - 2 * η := by rw [hη]; ring
    linarith
  have e1 : P ≤ W ^ s * (H : ℝ) ^ (s / 2 - maximalMomentSaving ε δ s) := by
    rw [hP, Real.mul_rpow hW (by positivity), ← Real.rpow_mul hH0.le]
    exact mul_le_mul_of_nonneg_left (hmono _ x1) (by positivity)
  have e2 : Ce * (H : ℝ) ^ (-δ) * lam ^ s ≤
      Ce * (H : ℝ) ^ (s / 2 - maximalMomentSaving ε δ s) := by
    rw [hlam, ← Real.rpow_mul hH0.le, mul_assoc, ← Real.rpow_add hH0]
    exact mul_le_mul_of_nonneg_left (hmono _ x2) hCe
  have e3 : lam ^ (s - 2) * (C₂ * (H : ℝ) ^ (1 + η)) ≤
      C₂ * (H : ℝ) ^ (s / 2 - maximalMomentSaving ε δ s) := by
    rw [hlam, ← Real.rpow_mul hH0.le, mul_left_comm, ← Real.rpow_add hH0]
    exact mul_le_mul_of_nonneg_left (hmono _ x3) hC₂
  calc _ ≤ _ := hint
    _ ≤ W ^ s * (H : ℝ) ^ (s / 2 - maximalMomentSaving ε δ s) +
        Ce * (H : ℝ) ^ (s / 2 - maximalMomentSaving ε δ s) +
        C₂ * (H : ℝ) ^ (s / 2 - maximalMomentSaving ε δ s) := add_le_add (add_le_add e1 e2) e3
    _ = _ := by ring

end GelfondSarnak.Spectral
