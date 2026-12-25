import GelfondSarnak.Morphic.RawLowerProof

/-!
# The centering terms: the coupling on multiples of `u`

Paper, proof of Proposition d:projected-flatness: "Restrict to multiples of `u` and use
(d:projected-multiplicativity), with total replacement error `O(L₀J/P₀)`."
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology GelfondSarnak.MorphicInputs
open scoped BigOperators ComplexConjugate

/-- (centering terms) The coupling on multiples of `d` with the cutoff kept:
`d E_{c'}[1_{d∣n} w_d conj(A°) S^{kd}(w_d A°)]` is `|a(d)|² E_{c'/d}[w_d conj(A°) S^k(w_d A°)]` up
to `16 ∑_{p∣d} 1/p` (steps 1–2 of `norm_corr_multiple_sub_le`). -/
theorem norm_corr_multiple_cut_sub_le {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {t : ℕ → ℝ} {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop) {d : ℕ} (hd : 1 ≤ d) {ξ ξd : Measure ModelPt}
    (hξ : IsPointLimit M (modelPoint N u t) ξ)
    (hξd : IsPointLimit (fun j => M j / d) (modelPoint N u t) ξd)
    (hS : MeasurePreserving modelShift ξ ξ) (hSd : MeasurePreserving modelShift ξd ξd)
    (hA : MemLp modelA 2 ξ) (hAd : MemLp modelA 2 ξd)
    (hu : ∀ j n, ‖u j n‖ ≤ 1) (hmult : ∀ j, CoprimeMultiplicative (u j)) {ad : ℂ}
    (had : Tendsto (fun j => aArr (u j) (t j) d) atTop (𝓝 ad))
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hφ01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (B : ℝ) (k : ℕ) :
    ‖(d : ℂ) * ∫ ω, graphTerm (fun ω => divF d ω * cutoffF φ B d ω) (cutoffF φ B d) (k * d)
        (fun ω => conj (projCoordFun ξ hS hA ω)) (projCoordFun ξ hS hA) ω ∂ξ -
      ((‖ad‖ ^ 2 : ℝ) : ℂ) * ∫ ω, (cutoffF φ B d ω : ℂ) * conj (projCoordFun ξd hSd hAd ω) *
        ((cutoffF φ B d (modelShift^[k] ω) : ℂ) *
          projCoordFun ξd hSd hAd (modelShift^[k] ω)) ∂ξd‖ ≤
      16 * ∑ p ∈ d.primeFactors, (1 : ℝ) / p := by
  haveI := hξ.1
  haveI := hξd.1
  have hMd := tendsto_div_const_of_tendsto hM hd
  have hMd1 : ∀ᶠ j in atTop, 1 ≤ M j / d := hMd.eventually_ge_atTop 1
  set A := projCoordFun ξ hS hA with hAdef
  set Ad := projCoordFun ξd hSd hAd with hAddef
  set w := cutoffF φ B d with hw
  have hAmeas : Measurable A := (Lp.stronglyMeasurable _).measurable
  have hAdmeas : Measurable Ad := (Lp.stronglyMeasurable _).measurable
  have hwc : Continuous w := continuous_cutoffF hφ B d
  have hw01 : ∀ ω, 0 ≤ w ω ∧ w ω ≤ 1 := fun ω => hφ01 _
  have hSkm : ∀ m : ℕ, Measurable (modelShift^[m]) := fun m =>
    continuous_modelShift.measurable.iterate m
  have hconj : Measurable (fun z : ℂ => conj z) := Complex.continuous_conj.measurable
  have hofR : Measurable (fun x : ℝ => (x : ℂ)) := Complex.measurable_ofReal
  have had1 : ‖ad‖ ≤ 1 := norm_le_of_tendsto_aArr hu had
  have had2 : ‖ad‖ ^ 2 ≤ 1 := by
    have := norm_nonneg ad
    nlinarith
  -- step 1: restriction to multiples of `d`
  set g : ModelPt → ℂ := fun ω => (w ω : ℂ) * conj (A ω) *
    ((w (modelShift^[k * d] ω) : ℂ) * A (modelShift^[k * d] ω)) with hg
  have hgm : Measurable g :=
    ((hofR.comp hwc.measurable).mul (hconj.comp hAmeas)).mul
      ((hofR.comp (hwc.measurable.comp (hSkm _))).mul (hAmeas.comp (hSkm _)))
  have hgraph : (fun ω => graphTerm (fun ω => divF d ω * w ω) w (k * d)
      (fun ω => conj (A ω)) A ω) = fun ω => (divF d ω : ℂ) * g ω := by
    funext ω
    simp only [graphTerm, hg]
    push_cast
    ring
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have h1 : (d : ℂ) * ∫ ω, graphTerm (fun ω => divF d ω * w ω) w (k * d)
      (fun ω => conj (A ω)) A ω ∂ξ = ∫ ω, g (multPt d ω) ∂ξd := by
    rw [hgraph, integral_divF_mul_eq hM hd hξ hξd hgm.aestronglyMeasurable, ← mul_assoc,
      mul_inv_cancel₀ hd0, one_mul]
  set Y : ModelPt → ℂ := fun ω => g (multPt d ω) with hY
  set Z : ModelPt → ℂ := fun ω => (w ω : ℂ) * conj (Ad ω) *
    ((w (modelShift^[k] ω) : ℂ) * Ad (modelShift^[k] ω)) with hZ
  set X : ModelPt → ℂ := fun ω => conj (Ad ω) * Ad (modelShift^[k] ω) with hX
  have hYm : Measurable Y := hgm.comp (measurable_multPt d)
  have hZm : Measurable Z :=
    ((hofR.comp hwc.measurable).mul (hconj.comp hAdmeas)).mul
      ((hofR.comp (hwc.measurable.comp (hSkm _))).mul (hAdmeas.comp (hSkm _)))
  have hXm : Measurable X := (hconj.comp hAdmeas).mul (hAdmeas.comp (hSkm _))
  have hYeq : ∀ ω, Y ω = (w (multPt d ω) : ℂ) * conj (A (multPt d ω)) *
      ((w (multPt d (modelShift^[k] ω)) : ℂ) * A (multPt d (modelShift^[k] ω))) := by
    intro ω
    simp only [hY, hg, modelShift_iterate_mul_multPt hd k ω]
  -- almost-sure facts on `ξd`
  have e1 : ∀ᵐ ω ∂ξd, w (multPt d ω) = w ω := ae_cutoffF_multPt hd hξd hMd1 hφ B
  have e1k : ∀ᵐ ω ∂ξd, w (multPt d (modelShift^[k] ω)) = w (modelShift^[k] ω) :=
    ae_comp_iterate hSd k e1
  have e2 : ∀ᵐ ω ∂ξd, copF d ω = 1 → A (multPt d ω) = ad * Ad ω :=
    ae_projMult hM hd hξ hξd hS hSd hA hAd hu hmult had
  have e2k : ∀ᵐ ω ∂ξd, copF d (modelShift^[k] ω) = 1 →
      A (multPt d (modelShift^[k] ω)) = ad * Ad (modelShift^[k] ω) :=
    ae_comp_iterate hSd k e2
  have e3 : ∀ᵐ ω ∂ξd, copF d ω = 0 ∨ copF d ω = 1 := ae_copF_mem hd hξd hMd1
  have e3k : ∀ᵐ ω ∂ξd, copF d (modelShift^[k] ω) = 0 ∨ copF d (modelShift^[k] ω) = 1 :=
    ae_comp_iterate hSd k e3
  have e4 : ∀ᵐ ω ∂ξd, ‖A (multPt d ω)‖ ≤ 2 :=
    ae_comp_multPt hM hd hξ hξd (ae_norm_projCoord_le hS hA)
  have e4k : ∀ᵐ ω ∂ξd, ‖A (multPt d (modelShift^[k] ω))‖ ≤ 2 := ae_comp_iterate hSd k e4
  have e5 : ∀ᵐ ω ∂ξd, ‖Ad ω‖ ≤ 2 := ae_norm_projCoord_le hSd hAd
  have e5k : ∀ᵐ ω ∂ξd, ‖Ad (modelShift^[k] ω)‖ ≤ 2 := ae_comp_iterate hSd k e5
  have hYb : ∀ᵐ ω ∂ξd, ‖Y ω‖ ≤ 4 := by
    filter_upwards [e4, e4k] with ω h4 h4k
    rw [hYeq]
    exact norm_wterm_le (hw01 _) (hw01 _) h4 h4k
  have hZb : ∀ᵐ ω ∂ξd, ‖Z ω‖ ≤ 4 := by
    filter_upwards [e5, e5k] with ω h5 h5k
    exact norm_wterm_le (hw01 _) (hw01 _) h5 h5k
  have hXb : ∀ᵐ ω ∂ξd, ‖X ω‖ ≤ 4 := by
    filter_upwards [e5, e5k] with ω h5 h5k
    have := norm_wterm_le (a := 1) (b := 1) (by norm_num) (by norm_num) h5 h5k
    simpa [hX] using this
  have hYi : Integrable Y ξd := Integrable.of_bound hYm.aestronglyMeasurable 4 hYb
  have hZi : Integrable Z ξd := Integrable.of_bound hZm.aestronglyMeasurable 4 hZb
  have hXi : Integrable X ξd := Integrable.of_bound hXm.aestronglyMeasurable 4 hXb
  -- step 2: the non-coprime part
  set c : ModelPt → ℝ := fun ω => 1 - copF d ω with hc
  have hci : Integrable c ξd := integrable_one_sub_copF d
  have hcki : Integrable (fun ω => c (modelShift^[k] ω)) ξd :=
    (hSd.iterate k).integrable_comp_of_integrable hci
  set r : ℂ := ((‖ad‖ ^ 2 : ℝ) : ℂ) with hr
  have hrn : ‖r‖ = ‖ad‖ ^ 2 := by
    rw [hr, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hr1 : ‖r‖ ≤ 1 := by rw [hrn]; exact had2
  have hc01 : ∀ x : ℝ, x = 0 ∨ x = 1 → 0 ≤ 1 - x := by
    rintro x (h | h) <;> rw [h] <;> norm_num
  have hYZ : ∀ᵐ ω ∂ξd, ‖Y ω - r * Z ω‖ ≤ 8 * (c ω + c (modelShift^[k] ω)) := by
    filter_upwards [e1, e1k, e2, e2k, e3, e3k, e4, e4k, e5, e5k] with ω h1 h1k h2 h2k h3 h3k
      h4 h4k h5 h5k
    have hc0 : 0 ≤ c ω := hc01 _ h3
    have hck0 : 0 ≤ c (modelShift^[k] ω) := hc01 _ h3k
    by_cases hcop : copF d ω = 1 ∧ copF d (modelShift^[k] ω) = 1
    · have heq : Y ω = r * Z ω := by
        rw [hYeq, h1, h1k, h2 hcop.1, h2k hcop.2, hr]
        simp only [hZ]
        rw [map_mul]
        have hn : ((‖ad‖ ^ 2 : ℝ) : ℂ) = conj ad * ad := by
          rw [Complex.conj_mul']; push_cast; ring
        rw [hn]
        ring
      rw [heq, sub_self, norm_zero]
      exact mul_nonneg (by norm_num) (add_nonneg hc0 hck0)
    · have h8 : 1 ≤ c ω + c (modelShift^[k] ω) := by
        rcases not_and_or.mp hcop with h | h
        · have : copF d ω = 0 := h3.resolve_right h
          have : c ω = 1 := by simp only [hc, this, sub_zero]
          linarith
        · have : copF d (modelShift^[k] ω) = 0 := h3k.resolve_right h
          have : c (modelShift^[k] ω) = 1 := by simp only [hc, this, sub_zero]
          linarith
      have hY4 : ‖Y ω‖ ≤ 4 := by
        rw [hYeq]; exact norm_wterm_le (hw01 _) (hw01 _) h4 h4k
      have hZ4 : ‖r * Z ω‖ ≤ 4 := by
        rw [norm_mul]
        calc ‖r‖ * ‖Z ω‖ ≤ 1 * 4 :=
              mul_le_mul hr1 (norm_wterm_le (hw01 _) (hw01 _) h5 h5k) (norm_nonneg _)
                zero_le_one
          _ = 4 := one_mul 4
      calc ‖Y ω - r * Z ω‖ ≤ ‖Y ω‖ + ‖r * Z ω‖ := norm_sub_le _ _
        _ ≤ 4 + 4 := add_le_add hY4 hZ4
        _ ≤ 8 * (c ω + c (modelShift^[k] ω)) := by linarith
  have hstep2 : ‖(∫ ω, Y ω ∂ξd) - r * ∫ ω, Z ω ∂ξd‖ ≤
      16 * ∑ p ∈ d.primeFactors, (1 : ℝ) / p := by
    rw [← integral_const_mul, ← integral_sub hYi (hZi.const_mul _)]
    calc ‖∫ ω, (Y ω - r * Z ω) ∂ξd‖ ≤ ∫ ω, 8 * (c ω + c (modelShift^[k] ω)) ∂ξd :=
          norm_integral_le_of_norm_le ((hci.add hcki).const_mul 8) hYZ
      _ = 8 * ((∫ ω, c ω ∂ξd) + ∫ ω, c (modelShift^[k] ω) ∂ξd) := by
          rw [integral_const_mul, integral_add hci hcki]
      _ = 16 * ∫ ω, c ω ∂ξd := by
          rw [integral_comp_iterate_eq hSd k hci.aestronglyMeasurable]; ring
      _ ≤ 16 * ∑ p ∈ d.primeFactors, (1 : ℝ) / p :=
          mul_le_mul_of_nonneg_left (integral_one_sub_copF_le hM hd hξd) (by norm_num)
  rw [h1]
  exact hstep2

end

end GelfondSarnak.Morphic
