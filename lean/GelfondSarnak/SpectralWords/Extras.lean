import GelfondSarnak.SpectralWords.WordTransfer
import GelfondSarnak.SpectralWords.Line
import GelfondSarnak.SharpMaximal.Sharp
import GelfondSarnak.SpectralGap.WordCarrier

/-!
# Paper: e:pisot-savings, e:maximal-strict and e:carrier

* `pisotSavingsStatement_holds`: e:line (`lineSubproductsExplicitStatement_holds`) on the positive
  column `|π σ^B|` and e:word-transfer (`wt_wordEstimate_of_line`) with `c = δ₀`, `a = τ`,
  `ω = ½ log θ - γ`.
* `maximalStrictStatement_holds`: (eq:main-word-exception) and the logarithm-free second moment
  (`SharpMaximal.maximalSecondNoLogStatement_holds`) through the height splitting
  `SharpMaximal.ch_moments_sharp`; its saving `min{sε, (1-s/2)δ}` is twice `κ_s`.
* `carrierStatement_holds`: copies `ex_carrier_two`, `ex_carrier_one` of `wo_carrier_two`,
  `wo_carrier_one` (`SpectralGap/WordCarrier.lean`) with a width constant `C_l` of arbitrary
  dependence on `l` (the original asks for `M l`); the carrier `woCarrier` and its dimension bound
  `dimH_woCarrier` (`SpectralGap/WordArcs.lean`). For `δ ≥ 1` the dimension bound `0` is the limit
  of the bounds for `δ' < 1`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.SpectralWords

open MeasureTheory Filter Topology Set
open GelfondSarnak.Spectral

variable {d b : ℕ}

/-! ## e:pisot-savings -/

/-- Paper: e:pisot-savings, `appendices/spectral.tex`. -/
theorem pisotSavingsStatement_holds : PisotSavingsStatement := by
  intro d σ θ hprim hθ hirr h hh G Γ coeff a₀ hmaj v hv hev g hg hsp b π hπ
  have ha₀ : 0 < a₀ := lt_of_lt_of_le
    (lm_integral_pos (letterTorusHaar d) (lm_majorant_continuous hmaj.1) hmaj.2.1) hmaj.2.2.2.1
  obtain ⟨-, hγ, hτ, hδ₀, -⟩ := lm_line_constants hθ.1 ha₀ hmaj.2.2.2.2 hh hg
  have hlθ : 0 < Real.log θ := Real.log_pos hθ.1
  have hγle : lineGamma θ a₀ h ≤ Real.log θ / 4 := min_le_right _ _
  set γ := lineGamma θ a₀ h with hγdef
  set τ := lineTau θ a₀ h with hτdef
  set δ₀ := lineDelta0 θ a₀ h g with hδ₀def
  have hε0 : 0 < γ / (2 * Real.log θ) := by positivity
  have hδ0 : 0 < min (1 / 2) (δ₀ / (2 * Real.log θ)) := lt_min (by norm_num) (by positivity)
  refine ⟨hε0, hδ0, ?_⟩
  obtain ⟨B, hB0, hB⟩ := wo_primitive_mem hprim
  have hpos : ∀ k, 0 < (outputWord σ π B k).length := wo_output_pos hB hπ
  obtain ⟨C, hC, hK⟩ := lineSubproductsExplicitStatement_holds σ θ hprim hθ hirr h hh G Γ coeff
    a₀ hmaj v hv hev g hg hsp (fun k => (outputWord σ π B k).length) hpos
  have hω : 0 < Real.log θ / 2 - γ := by linarith
  refine wt_wordEstimate_of_line hθ hB0 hB hpos (max C 1) δ₀ τ (Real.log θ / 2 - γ)
    (lt_of_lt_of_le one_pos (le_max_right _ _)) hδ₀ hτ.le hω ?_ _ _ hε0 ?_ ?_
  · intro K hK1
    obtain ⟨E, hEm, hEb, hEt⟩ := hK K hK1
    refine ⟨E, hEm, hEb.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)), fun t ht i m him => ?_⟩
    refine (hEt t ht i m him).trans ?_
    have h1 : (1 : ℝ) ≤ max C 1 := le_max_right _ _
    have h2 : 0 ≤ Real.exp (τ * K) * Real.exp ((Real.log θ / 2 - γ) * m) := by positivity
    calc Real.exp (τ * K) * Real.exp ((Real.log θ / 2 - γ) * m)
        = 1 * (Real.exp (τ * K) * Real.exp ((Real.log θ / 2 - γ) * m)) := (one_mul _).symm
      _ ≤ max C 1 * (Real.exp (τ * K) * Real.exp ((Real.log θ / 2 - γ) * m)) :=
          mul_le_mul_of_nonneg_right h1 h2
      _ = max C 1 * Real.exp (τ * K) * Real.exp ((Real.log θ / 2 - γ) * m) := by ring
  · have e : 1 / 2 - (τ + (Real.log θ / 2 - γ)) / Real.log θ = 7 * γ / (8 * Real.log θ) := by
      rw [hτdef, lineTau, ← hγdef]
      field_simp
      ring
    rw [e, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · exact (min_le_right _ _).trans (div_le_div_of_nonneg_left hδ₀.le hlθ (by linarith))

/-! ## e:maximal-strict -/

/-- Paper: e:maximal-strict, `appendices/spectral.tex`. -/
theorem maximalStrictStatement_holds : MaximalStrictStatement := by
  intro d b σ hprim π hπ ε δ hε hδ hW s hs hs2
  have hs2' : 0 < 1 - s / 2 := by linarith
  have hsharp : 0 < SharpMaximal.sharpMomentSaving ε δ s :=
    lt_min (mul_pos hs hε) (mul_pos hs2' hδ)
  refine ⟨hsharp, fun l hl => ?_⟩
  obtain ⟨Cπ, Cl, E, hCπ, hCl, hEm, hEb, hpt⟩ := hW
  obtain ⟨C₂, hC₂, h2⟩ := SharpMaximal.maximalSecondNoLogStatement_holds d b σ hprim π hπ l hl
  have hw := hCl l
  refine ⟨Cl l ^ s + Cπ + C₂, by positivity, fun H hH => ?_⟩
  have hH1 : 1 ≤ H := by omega
  obtain ⟨⟨-, m1⟩, ⟨-, m2⟩, ⟨-, m3⟩, ⟨-, m4⟩⟩ := h2 H hH
  have hX : 0 ≤ Cl l * (H : ℝ) ^ (1 / 2 - ε) := by positivity
  have key : ∀ A : FrequencyCircle → ℝ, (∀ t, 0 ≤ A t) → Continuous A →
      (∀ t ∉ E H, A t ≤ Cl l * (H : ℝ) ^ (1 / 2 - ε)) →
      (∫ t, A t ^ 2 ∂circleHaar) ≤ C₂ * H →
      SharpMaximal.MomentBound A s (Cl l ^ s + Cπ + C₂) (SharpMaximal.sharpMomentSaving ε δ s) H :=
    fun A hA0 hAc hpt' hA2 =>
      ⟨wo_integrable (hAc.rpow_const fun _ => Or.inr hs.le),
        SharpMaximal.ch_moments_sharp hA0 hAc hCπ hw hC₂ hs hs2 hH1 (hEm H) (hEb H hH) hpt' hA2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact key _ (SharpMaximal.maximalWordSumTwo_nonneg' σ π H l)
      (SharpMaximal.continuous_maximalWordSumTwo' σ π H l) (fun t ht => (hpt H l hH hl t ht).1) m1
  · exact key _ (SharpMaximal.maximalWordSumOne_nonneg' σ π H l)
      (SharpMaximal.continuous_maximalWordSumOne' σ π H l)
      (fun t ht => (hpt H l hH hl t ht).2.1) m2
  · exact key _ (SharpMaximal.maximalIntervalSumTwo_nonneg σ π H l)
      (SharpMaximal.continuous_maximalIntervalSumTwo σ π H l)
      (fun t ht => SharpMaximal.maximalIntervalSumTwo_le_of hX fun x hx a F hF =>
        (hpt H l hH hl t ht).2.2.1 x hx a F hF) m3
  · exact key _ (SharpMaximal.maximalIntervalSumOne_nonneg σ π H l)
      (SharpMaximal.continuous_maximalIntervalSumOne σ π H l)
      (fun t ht => SharpMaximal.maximalIntervalSumOne_le_of hX fun x hx a F hF =>
        (hpt H l hH hl t ht).2.2.2 x hx a F hF) m4

/-! ## e:carrier -/

section Carrier

variable {σ : Substitution (Fin d)} {π : WordOutput d b} {E : ℕ → Set FrequencyCircle} {ε : ℝ}

/-- Paper: e:carrier, one-sided. Copy of `Spectral.wo_carrier_one`
(`SpectralGap/WordCarrier.lean`) with an arbitrary width constant `C_l` and the bound for the
coefficient sequences of the output space only. -/
theorem ex_carrier_one (hε : 0 < ε) (Cl : ℕ → ℝ) (hCl : ∀ l, 0 ≤ Cl l)
    (hb : ∀ H l : ℕ, 1 ≤ H → 1 ≤ l → ∀ t ∉ E H, ∀ x ∈ outputSpaceOne σ π,
      ∀ F : (Fin l → Fin b) → ℂ, (∀ w, ‖F w‖ ≤ 1) →
        ‖∑ j ∈ Finset.range H, woCoeffOne x 0 l F j * (fourier 1 t : ℂ) ^ j‖ ≤
          Cl l * (H : ℝ) ^ (1 / 2 - ε)) :
    IsCommonSpectralCarrier (outputSpaceOne σ π) shiftOne (woCarrier E) := by
  refine wo_commonCarrier hε (p := fun n x k => if k ≤ n then x k else x 0) (fun n => ?_)
    (fun x => ?_) (fun _ => 0) (fun h n => ?_)
  · refine measurable_pi_iff.mpr fun k => ?_
    split_ifs
    · exact measurable_pi_apply k
    · exact measurable_pi_apply 0
  · rw [tendsto_pi_nhds]
    intro k
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    simp only [hn, ↓reduceIte]
  · have hC := hCl (n + 1)
    refine ⟨(‖h‖ + 1) * Cl (n + 1), by positivity, fun x hx H hH t ht => ?_⟩
    have hs := wo_scaled_bound (l := n + 1) (H := H) (z := (fourier 1 t : ℂ))
      (N := ‖h‖ + 1) (by positivity)
      (S := {c | ∃ F : (Fin (n + 1) → Fin b) → ℂ, (∀ w, ‖F w‖ ≤ 1) ∧
        c = woCoeffOne x 0 (n + 1) F})
      (c := woCoeffOne x 0 (n + 1)) (fun F hF => ⟨F, hF, rfl⟩) (fun F j => rfl)
      (fun c hc => by
        obtain ⟨F, hF, rfl⟩ := hc
        exact hb H (n + 1) hH (by omega) t ht x hx F hF)
      (fun w => h (fun k => if hk : k ≤ n then w ⟨k, by omega⟩ else w ⟨0, by omega⟩))
      (fun w => (h.norm_coe_le_norm _).trans (by linarith))
    rw [← mul_assoc] at hs
    refine le_trans (le_of_eq ?_) hs
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [woCoeffOne, shiftOne_iterate]
    congr 2
    funext k
    split_ifs <;> simp

/-- Paper: e:carrier, two-sided. Copy of `Spectral.wo_carrier_two`
(`SpectralGap/WordCarrier.lean`) with an arbitrary width constant `C_l`. -/
theorem ex_carrier_two (hε : 0 < ε) (Cl : ℕ → ℝ) (hCl : ∀ l, 0 ≤ Cl l)
    (hb : ∀ H l : ℕ, 1 ≤ H → 1 ≤ l → ∀ t ∉ E H, ∀ x ∈ outputSpaceTwo σ π,
      ∀ F : (Fin l → Fin b) → ℂ, (∀ w, ‖F w‖ ≤ 1) →
        ‖∑ j ∈ Finset.range H, woCoeffTwo x 0 l F j * (fourier 1 t : ℂ) ^ j‖ ≤
          Cl l * (H : ℝ) ^ (1 / 2 - ε)) :
    IsCommonSpectralCarrier (outputSpaceTwo σ π) shiftTwo (woCarrier E) := by
  refine wo_commonCarrier hε
    (p := fun n x k => if -(n : ℤ) ≤ k ∧ k ≤ n then x k else x 0) (fun n => ?_)
    (fun x => ?_) (fun n => n) (fun h n => ?_)
  · refine measurable_pi_iff.mpr fun k => ?_
    split_ifs
    · exact measurable_pi_apply k
    · exact measurable_pi_apply 0
  · rw [tendsto_pi_nhds]
    intro k
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop k.natAbs] with n hn
    have hk : -(n : ℤ) ≤ k ∧ k ≤ n := by omega
    simp only [hk, and_self, ↓reduceIte]
  · have hC := hCl (2 * n + 1)
    refine ⟨(‖h‖ + 1) * Cl (2 * n + 1), by positivity, fun x hx H hH t ht => ?_⟩
    have hs := wo_scaled_bound (l := 2 * n + 1) (H := H) (z := (fourier 1 t : ℂ))
      (N := ‖h‖ + 1) (by positivity)
      (S := {c | ∃ F : (Fin (2 * n + 1) → Fin b) → ℂ, (∀ w, ‖F w‖ ≤ 1) ∧
        c = woCoeffTwo x 0 (2 * n + 1) F})
      (c := woCoeffTwo x 0 (2 * n + 1)) (fun F hF => ⟨F, hF, rfl⟩) (fun F j => rfl)
      (fun c hc => by
        obtain ⟨F, hF, rfl⟩ := hc
        exact hb H (2 * n + 1) hH (by omega) t ht x hx F hF)
      (fun w => h (fun k : ℤ => if hk : -(n : ℤ) ≤ k ∧ k ≤ n then w ⟨(n + k).toNat, by omega⟩
        else w ⟨n, by omega⟩))
      (fun w => (h.norm_coe_le_norm _).trans (by linarith))
    rw [← mul_assoc] at hs
    refine le_trans (le_of_eq ?_) hs
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [woCoeffTwo, shiftTwo_iterate]
    congr 2
    funext k
    split_ifs with hk
    · congr 1
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    · congr 1
      ring

end Carrier

/-- Paper: e:carrier, `sections/spectral-carrier.tex`. -/
theorem carrierStatement_holds : CarrierStatement := by
  intro d b σ π ε δ hε hδ hW
  classical
  obtain ⟨Cπ, Cl, E, hCπ, hCl, hEm, hEb, hpt⟩ := hW
  set E' : ℕ → Set FrequencyCircle := fun H => if 2 ≤ H then E H else univ with hE'
  set Ce := max Cπ 1 with hCe
  have hCe0 : 0 ≤ Ce := le_trans zero_le_one (le_max_right _ _)
  have hE'm : ∀ H, MeasurableSet (E' H) := fun H => by
    simp only [hE']
    split_ifs
    · exact hEm H
    · exact MeasurableSet.univ
  have hE'b : ∀ δ' : ℝ, δ' ≤ δ → ∀ H : ℕ, 1 ≤ H →
      circleHaar (E' H) ≤ ENNReal.ofReal (Ce * (H : ℝ) ^ (-δ')) := by
    intro δ' hδ' H hH
    have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
    simp only [hE']
    split_ifs with h2
    · refine (hEb H h2).trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le hH1 (by linarith))
        (by positivity) hCe0
    · have hH1' : H = 1 := by omega
      subst hH1'
      rw [measure_univ, Nat.cast_one, Real.one_rpow, mul_one, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have hbound : ∀ H l : ℕ, 1 ≤ H → 1 ≤ l → ∀ t ∉ E' H, 2 ≤ H ∧ t ∉ E H := by
    intro H l hH hl t ht
    by_cases h2 : 2 ≤ H
    · simp only [hE', h2, ↓reduceIte] at ht
      exact ⟨h2, ht⟩
    · simp only [hE', h2, ↓reduceIte] at ht
      exact absurd (mem_univ t) ht
  refine ⟨woCarrier E', measurableSet_woCarrier E', ?_, ?_, ?_⟩
  · have hdim : ∀ δ' : ℝ, δ' < 1 → δ' ≤ δ → dimH (woCarrier E') ≤ ENNReal.ofReal (1 - δ') :=
      fun δ' h1 h2 => dimH_woCarrier hE'm hCe0 h1 (hE'b δ' h2)
    rcases lt_or_ge δ 1 with hδ1 | hδ1
    · exact hdim δ hδ1 le_rfl
    · rw [ENNReal.ofReal_of_nonpos (by linarith)]
      by_contra hcon
      push Not at hcon
      obtain ⟨r, hr0, hr1, hr2⟩ := ENNReal.lt_iff_exists_real_btwn.mp hcon
      have hrpos : 0 < r := ENNReal.ofReal_pos.mp hr1
      have h3 := hdim (max (1 - r) (1 / 2)) (max_lt (by linarith) (by norm_num))
        (max_le (by linarith) (by linarith))
      have h4 : ENNReal.ofReal (1 - max (1 - r) (1 / 2)) ≤ ENNReal.ofReal r :=
        ENNReal.ofReal_le_ofReal (by have := le_max_left (1 - r) (1 / 2); linarith)
      exact absurd (h3.trans h4) (not_le.mpr hr2)
  · refine ex_carrier_two hε Cl hCl fun H l hH hl t ht x hx F hF => ?_
    obtain ⟨h2, ht'⟩ := hbound H l hH hl t ht
    rw [← norm_cylinderSumTwo]
    exact (hpt H l h2 hl t ht').2.2.1 x hx 0 F hF
  · refine ex_carrier_one hε Cl hCl fun H l hH hl t ht x hx F hF => ?_
    obtain ⟨h2, ht'⟩ := hbound H l hH hl t ht
    rw [← norm_cylinderSumOne]
    exact (hpt H l h2 hl t ht').2.2.2 x hx 0 F hF

end GelfondSarnak.SpectralWords
