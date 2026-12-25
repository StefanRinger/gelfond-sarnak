import GelfondSarnak.SharpMaximal.SecondMoment
import GelfondSarnak.SpectralGap.MasterE

/-!
# The sharper interpolation

Paper: e:maximal-second-sharp, second part. On the complement of `E_H` the maximal function is
at most `C_{π,l} H^{1/2-ε}`; on `E_H` the function is split at the height `λ = H^{(1+δ)/2}`
(instead of Hölder's inequality, as in `wo_moments`), and the logarithm-free second moment
`∫ A² ≤ C₂ H` gives the saving `κ_s^sharp = min {s ε, (1 - s/2) δ}`. The exceptional sets, the
exponents and the carrier are those of the given word conclusion.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.SharpMaximal

open MeasureTheory
open GelfondSarnak.Spectral

/-- Paper: e:maximal-second-sharp (and e:maximal-strict with the logarithm-free second
moment). -/
theorem ch_moments_sharp {A : FrequencyCircle → ℝ} (hA0 : ∀ t, 0 ≤ A t) (hAc : Continuous A)
    {ε δ Ce W C₂ s : ℝ} (hCe : 0 ≤ Ce) (hW : 0 ≤ W) (hC₂ : 0 ≤ C₂)
    (hs : 0 < s) (hs2 : s < 2) {H : ℕ} (hH : 1 ≤ H) {E : Set FrequencyCircle}
    (hE : MeasurableSet E) (hEb : circleHaar E ≤ ENNReal.ofReal (Ce * (H : ℝ) ^ (-δ)))
    (hpt : ∀ t ∉ E, A t ≤ W * (H : ℝ) ^ (1 / 2 - ε))
    (h2 : (∫ t, A t ^ 2 ∂circleHaar) ≤ C₂ * H) :
    (∫ t, A t ^ s ∂circleHaar) ≤
      (W ^ s + Ce + C₂) * (H : ℝ) ^ (s / 2 - sharpMomentSaving ε δ s) := by
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hH0 : (0 : ℝ) < H := by linarith
  set lam : ℝ := (H : ℝ) ^ ((1 + δ) / 2) with hlam
  have hlam0 : 0 < lam := Real.rpow_pos_of_pos hH0 _
  set P : ℝ := (W * (H : ℝ) ^ (1 / 2 - ε)) ^ s with hP
  have hP0 : 0 ≤ P := by positivity
  have hpoint : ∀ t, A t ^ s ≤ P + E.indicator (fun _ => lam ^ s) t + lam ^ (s - 2) * A t ^ 2 := by
    intro t
    have hc : 0 ≤ lam ^ (s - 2) * A t ^ 2 := by
      have := hA0 t
      positivity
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
  have hAs : Integrable (fun t => A t ^ s) circleHaar :=
    wo_integrable (hAc.rpow_const fun _ => Or.inr hs.le)
  have hi1 : Integrable (E.indicator (fun _ => lam ^ s)) circleHaar :=
    (integrable_const _).indicator hE
  have hi2 : Integrable (fun t => lam ^ (s - 2) * A t ^ 2) circleHaar :=
    wo_integrable (continuous_const.mul (hAc.pow 2))
  have hi3 : Integrable (fun t => P + E.indicator (fun _ => lam ^ s) t) circleHaar :=
    (integrable_const _).add hi1
  have hEr : circleHaar.real E ≤ Ce * (H : ℝ) ^ (-δ) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hEb
  have hint : (∫ t, A t ^ s ∂circleHaar) ≤ P + Ce * (H : ℝ) ^ (-δ) * lam ^ s +
      lam ^ (s - 2) * (C₂ * H) := by
    refine (integral_mono hAs (hi3.add hi2) hpoint).trans ?_
    rw [integral_add' hi3 hi2, integral_add (integrable_const _) hi1, integral_const_mul,
      integral_indicator_const _ hE]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    gcongr
  have hκ1 : sharpMomentSaving ε δ s ≤ s * ε := min_le_left _ _
  have hκ2 : sharpMomentSaving ε δ s ≤ (1 - s / 2) * δ := min_le_right _ _
  have hmono : ∀ x : ℝ, x ≤ s / 2 - sharpMomentSaving ε δ s →
      (H : ℝ) ^ x ≤ (H : ℝ) ^ (s / 2 - sharpMomentSaving ε δ s) := fun x hx =>
    Real.rpow_le_rpow_of_exponent_le hH1 hx
  have x1 : (1 / 2 - ε) * s ≤ s / 2 - sharpMomentSaving ε δ s := by linarith
  have x2 : -δ + (1 + δ) / 2 * s ≤ s / 2 - sharpMomentSaving ε δ s := by
    have : -δ + (1 + δ) / 2 * s = s / 2 - (1 - s / 2) * δ := by ring
    linarith
  have x3 : (1 + δ) / 2 * (s - 2) + 1 ≤ s / 2 - sharpMomentSaving ε δ s := by
    have : (1 + δ) / 2 * (s - 2) + 1 = s / 2 - (1 - s / 2) * δ := by ring
    linarith
  have e1 : P ≤ W ^ s * (H : ℝ) ^ (s / 2 - sharpMomentSaving ε δ s) := by
    rw [hP, Real.mul_rpow hW (by positivity), ← Real.rpow_mul hH0.le]
    exact mul_le_mul_of_nonneg_left (hmono _ x1) (by positivity)
  have e2 : Ce * (H : ℝ) ^ (-δ) * lam ^ s ≤
      Ce * (H : ℝ) ^ (s / 2 - sharpMomentSaving ε δ s) := by
    rw [hlam, ← Real.rpow_mul hH0.le, mul_assoc, ← Real.rpow_add hH0]
    exact mul_le_mul_of_nonneg_left (hmono _ x2) hCe
  have e3 : lam ^ (s - 2) * (C₂ * H) ≤ C₂ * (H : ℝ) ^ (s / 2 - sharpMomentSaving ε δ s) := by
    rw [hlam, ← Real.rpow_mul hH0.le]
    have e4 : (H : ℝ) ^ ((1 + δ) / 2 * (s - 2)) * (C₂ * H) =
        C₂ * (H : ℝ) ^ ((1 + δ) / 2 * (s - 2) + 1) := by
      rw [Real.rpow_add_one hH0.ne']
      ring
    rw [e4]
    exact mul_le_mul_of_nonneg_left (hmono _ x3) hC₂
  calc _ ≤ _ := hint
    _ ≤ W ^ s * (H : ℝ) ^ (s / 2 - sharpMomentSaving ε δ s) +
        Ce * (H : ℝ) ^ (s / 2 - sharpMomentSaving ε δ s) +
        C₂ * (H : ℝ) ^ (s / 2 - sharpMomentSaving ε δ s) := add_le_add (add_le_add e1 e2) e3
    _ = _ := by ring

variable {d b : ℕ}

theorem maximalIntervalSumTwo_le_of {σ : Substitution (Fin d)} {π : WordOutput d b} {H l : ℕ}
    {t : FrequencyCircle} {X : ℝ} (hX : 0 ≤ X)
    (h : ∀ x ∈ outputSpaceTwo σ π, ∀ (a : ℤ) (F : (Fin l → Fin b) → ℂ), (∀ w, ‖F w‖ ≤ 1) →
      ‖cylinderSumTwo x a H l F t‖ ≤ X) : maximalIntervalSumTwo σ π H l t ≤ X :=
  Real.sSup_le (by rintro r ⟨x, hx, a, F, hF, rfl⟩; exact h x hx a F hF) hX

theorem maximalIntervalSumOne_le_of {σ : Substitution (Fin d)} {π : WordOutput d b} {H l : ℕ}
    {t : FrequencyCircle} {X : ℝ} (hX : 0 ≤ X)
    (h : ∀ x ∈ outputSpaceOne σ π, ∀ (a : ℕ) (F : (Fin l → Fin b) → ℂ), (∀ w, ‖F w‖ ≤ 1) →
      ‖cylinderSumOne x a H l F t‖ ≤ X) : maximalIntervalSumOne σ π H l t ≤ X :=
  Real.sSup_le (by rintro r ⟨x, hx, a, F, hF, rfl⟩; exact h x hx a F hF) hX

theorem maximalWordSumTwo_nonneg' (σ : Substitution (Fin d)) (π : WordOutput d b) (H l : ℕ)
    (t : FrequencyCircle) : 0 ≤ maximalWordSumTwo σ π H l t := by
  rw [maximalWordSumTwo_eq]
  exact woMax_nonneg _ H t

theorem maximalWordSumOne_nonneg' (σ : Substitution (Fin d)) (π : WordOutput d b) (H l : ℕ)
    (t : FrequencyCircle) : 0 ≤ maximalWordSumOne σ π H l t := by
  rw [maximalWordSumOne_eq]
  exact woMax_nonneg _ H t

/-- Paper: e:maximal-second-sharp, second part, for one word conclusion. -/
theorem sharpMomentConclusion_of {σ : Substitution (Fin d)} {θ : ℝ} {π : WordOutput d b}
    (hprim : IsPrimitive σ) (hπ : NontrivialOutput π) (W : WordSpectralConclusion σ θ π) :
    SharpMomentConclusion W := by
  intro s hs hs2
  have hε := W.epsilon_pos
  have hδ := W.delta_pos
  have hs2' : 0 < 1 - s / 2 := by linarith
  refine ⟨lt_min (mul_pos hs hε) (mul_pos hs2' hδ), fun l hl => ?_⟩
  obtain ⟨C₂, hC₂, h2⟩ := maximalSecondNoLogStatement_holds d b σ hprim π hπ l hl
  have hw := W.widthConstant_nonneg l
  have hCe := W.exceptionalConstant_nonneg
  refine ⟨W.widthConstant l ^ s + W.exceptionalConstant + C₂,
    add_nonneg (add_nonneg (Real.rpow_nonneg hw s) hCe) hC₂, fun H hH => ?_⟩
  have hH1 : 1 ≤ H := by omega
  obtain ⟨⟨-, m1⟩, ⟨-, m2⟩, ⟨-, m3⟩, ⟨-, m4⟩⟩ := h2 H hH
  have hX : 0 ≤ W.widthConstant l * (H : ℝ) ^ (1 / 2 - W.epsilon) := by positivity
  have key : ∀ A : FrequencyCircle → ℝ, (∀ t, 0 ≤ A t) → Continuous A →
      (∀ t ∉ W.exceptionalSet H, A t ≤ W.widthConstant l * (H : ℝ) ^ (1 / 2 - W.epsilon)) →
      (∫ t, A t ^ 2 ∂circleHaar) ≤ C₂ * H →
      MomentBound A s (W.widthConstant l ^ s + W.exceptionalConstant + C₂)
        (sharpMomentSaving W.epsilon W.delta s) H := fun A hA0 hAc hpt hA2 =>
    ⟨wo_integrable (hAc.rpow_const fun _ => Or.inr hs.le),
      ch_moments_sharp hA0 hAc hCe hw hC₂ hs hs2 hH1 (W.exceptional_measurable H)
        (W.exceptional_bound H hH) hpt hA2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact key _ (maximalWordSumTwo_nonneg' σ π H l) (W.maximal_continuous_two H l)
      (fun t ht => W.maximal_bound_two H l hH hl t ht) m1
  · exact key _ (maximalWordSumOne_nonneg' σ π H l) (W.maximal_continuous_one H l)
      (fun t ht => W.maximal_bound_one H l hH hl t ht) m2
  · exact key _ (maximalIntervalSumTwo_nonneg σ π H l) (continuous_maximalIntervalSumTwo σ π H l)
      (fun t ht => maximalIntervalSumTwo_le_of hX fun x hx a F hF =>
        W.interval_bound_two H l hH hl t ht x hx a F hF) m3
  · exact key _ (maximalIntervalSumOne_nonneg σ π H l) (continuous_maximalIntervalSumOne σ π H l)
      (fun t ht => maximalIntervalSumOne_le_of hX fun x hx a F hF =>
        W.interval_bound_one H l hH hl t ht x hx a F hF) m4

/-- Paper: e:maximal-second-sharp, second part, transfer form. -/
theorem maximalSecondSharpStatement_holds : MaximalSecondSharpStatement :=
  fun _ _ _ _ hprim _ hπ W => sharpMomentConclusion_of hprim hπ W

/-- Paper: e:maximal-second-sharp, second part, in the paper's form: under the hypotheses of
master:E. -/
theorem maximalSecondSharpMasterEStatement_holds : MaximalSecondSharpMasterEStatement := by
  intro d b σ θ hprim hθ hclass π hπ
  have hwords : Nonempty (WordSpectralConclusion σ θ π) := by
    rcases hclass with ⟨hirr, hpisot⟩ | hd
    · exact (masterE_pisot σ θ hprim hθ hirr hpisot).words b π hπ
    · subst hd
      exact (masterE_binary σ θ hprim hθ).words b π hπ
  obtain ⟨W⟩ := hwords
  exact ⟨W, sharpMomentConclusion_of hprim hπ W⟩

/-- Paper: e:maximal-second-sharp (Corollary "Maximal second moment and sharper
interpolation"), complete and without hypotheses. -/
theorem maximalSecondSharpCorollary_holds : MaximalSecondSharpCorollaryStatement :=
  ⟨maximalSecondNoLogStatement_holds, maximalSecondSharpStatement_holds,
    maximalSecondSharpMasterEStatement_holds⟩

end GelfondSarnak.SharpMaximal
