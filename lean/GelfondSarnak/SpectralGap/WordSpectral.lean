import GelfondSarnak.SpectralGap.WordArcs
import GelfondSarnak.Morphic.SpectralClass
import GelfondSarnak.MorphicInputs.HerglotzProof
import GelfondSarnak.MorphicInputs.SpectralDominationProof
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Spectral measures and the common carrier

Paper: e:carrier. If the exponential sums of an observable along almost every orbit are small
outside the sets `E H`, its spectral measure is carried by `woCarrier E`; the property passes to
limits in `L²`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory Filter Topology Set
open scoped BigOperators ENNReal NNReal ComplexConjugate InnerProductSpace

open GelfondSarnak.Morphic (IsSpectralMeasure norm_sq_poly_eq_integral)

theorem wo_fourier_one_add (x y : FrequencyCircle) :
    (fourier 1 (x + y) : ℂ) = fourier 1 x * fourier 1 y := by
  simp only [fourier_apply, one_zsmul, AddCircle.toCircle_add, Circle.coe_mul]

section System

variable {X : Type} [MeasurableSpace X] {T : X → X} {μ : Measure X}

/-- The Koopman isometry. -/
def woKoopman (hT : MeasurePreserving T μ μ) : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℂ T hT

theorem woKoopman_iterate (hT : MeasurePreserving T μ μ) {f : X → ℂ} (hf : MemLp f 2 μ) (n : ℕ) :
    (⇑(woKoopman hT))^[n] (hf.toLp f) =
      (hf.comp_measurePreserving (hT.iterate n)).toLp (f ∘ T^[n]) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    exact Lp.toLp_compMeasurePreserving _ hT

theorem wo_correlation_eq (hT : MeasurePreserving T μ μ) {f : X → ℂ} (hf : MemLp f 2 μ) (n : ℕ) :
    ⟪hf.toLp f, (⇑(woKoopman hT))^[n] (hf.toLp f)⟫_ℂ = ∫ x, f ((T^[n]) x) * conj (f x) ∂μ := by
  rw [woKoopman_iterate, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp,
    (hf.comp_measurePreserving (hT.iterate n)).coeFn_toLp] with x h1 h2
  rw [h1, h2, RCLike.inner_apply]
  rfl

theorem isCorrelationSpectralMeasure_iff (hT : MeasurePreserving T μ μ) {f : X → ℂ}
    (hf : MemLp f 2 μ) (ν : Measure FrequencyCircle) :
    IsCorrelationSpectralMeasure T μ f ν ↔ IsSpectralMeasure (woKoopman hT) (hf.toLp f) ν := by
  unfold IsCorrelationSpectralMeasure IsSpectralMeasure
  simp_rw [wo_correlation_eq hT hf]

variable [IsProbabilityMeasure μ]

/-- Orbit sums that are small almost everywhere give small twisted sums in `L²`. -/
theorem wo_orbit_norm_le (hT : MeasurePreserving T μ μ) {f : X → ℂ} (hf : MemLp f 2 μ) (H : ℕ)
    (z : ℂ) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ᵐ x ∂μ, ‖∑ j ∈ Finset.range H, f ((T^[j]) x) * z ^ j‖ ≤ R) :
    ‖∑ j ∈ Finset.range H, z ^ j • (⇑(woKoopman hT))^[j] (hf.toLp f)‖ ≤ R := by
  have hb := Lp.norm_le_of_ae_bound (p := 2)
    (f := ∑ j ∈ Finset.range H, z ^ j • (⇑(woKoopman hT))^[j] (hf.toLp f)) hR ?_
  · simpa [measureUnivNNReal] using hb
  have h1 : ∀ᵐ x ∂μ, ∀ j : ℕ, (z ^ j • (⇑(woKoopman hT))^[j] (hf.toLp f) : Lp ℂ 2 μ) x =
      z ^ j * f ((T^[j]) x) := by
    rw [ae_all_iff]
    intro j
    rw [woKoopman_iterate hT hf j]
    filter_upwards [(hf.comp_measurePreserving (hT.iterate j)).coeFn_toLp,
      Lp.coeFn_smul (z ^ j) ((hf.comp_measurePreserving (hT.iterate j)).toLp (f ∘ T^[j]))]
      with x h2 h3
    rw [h3, Pi.smul_apply, h2, smul_eq_mul]
    rfl
  filter_upwards [h, h1, Lp.coeFn_finsetSum (Finset.range H)
    (fun j => (z ^ j • (⇑(woKoopman hT))^[j] (hf.toLp f) : Lp ℂ 2 μ))] with x h2 h3 h4
  rw [h4, Finset.sum_apply]
  simp_rw [h3]
  simpa only [mul_comm] using h2

end System

section Hilbert

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {U : V →ₗᵢ[ℂ] V} {v : V}
  {ν : Measure FrequencyCircle}

/-- Mass of an arc not contained in `-E_H`. -/
theorem wo_arc_mass (hν : IsSpectralMeasure U v ν) {H i : ℕ} (hH : 0 < H) {x : FrequencyCircle}
    (hx : x ∈ woArc (16 * H) i) {R : ℝ}
    (h : ‖∑ j ∈ Finset.range H, (fourier 1 (-x) : ℂ) ^ j • (⇑U)^[j] v‖ ≤ R) :
    ν.real (woArc (16 * H) i) ≤ 4 * R ^ 2 / H ^ 2 := by
  have := hν.1
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  have h1 := norm_sq_poly_eq_integral hν H (fun j => (fourier 1 (-x) : ℂ) ^ j)
  have h2 : ∀ s : FrequencyCircle, ∑ k ∈ Finset.range H, (fourier 1 (-x) : ℂ) ^ k *
      fourier (k : ℤ) s = ∑ k ∈ Finset.range H, (fourier 1 (-x + s) : ℂ) ^ k := fun s => by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [fourier_natCast_eq_pow, ← mul_pow, ← wo_fourier_one_add]
  simp_rw [h2] at h1
  have hc : Continuous fun s : FrequencyCircle =>
      ‖∑ k ∈ Finset.range H, (fourier 1 (-x + s) : ℂ) ^ k‖ ^ 2 :=
    (continuous_finsetSum _ fun k _ => (((fourier 1).continuous.comp
      (continuous_const.add continuous_id)).pow k)).norm.pow 2
  have h3 := mul_meas_ge_le_integral_of_nonneg (μ := ν)
    (Eventually.of_forall fun s => sq_nonneg ‖∑ k ∈ Finset.range H, (fourier 1 (-x + s) : ℂ) ^ k‖)
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) ((H / 2 : ℝ) ^ 2)
  rw [← h1] at h3
  have h4 : ν.real (woArc (16 * H) i) ≤ ν.real {s | ((H : ℝ) / 2) ^ 2 ≤
      ‖∑ k ∈ Finset.range H, (fourier 1 (-x + s) : ℂ) ^ k‖ ^ 2} :=
    measureReal_mono fun s hs =>
      pow_le_pow_left₀ (by positivity) (wo_kernel_lower hH hx hs) 2
  have h5 : ((H : ℝ) / 2) ^ 2 * ν.real (woArc (16 * H) i) ≤ R ^ 2 :=
    (mul_le_mul_of_nonneg_left h4 (by positivity)).trans
      (h3.trans (pow_le_pow_left₀ (norm_nonneg _) h 2))
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- Paper: e:carrier. Vectors with small exponential sums have spectral measure on the common
carrier. -/
theorem wo_carrier_of_bound (hν : IsSpectralMeasure U v ν) {E : ℕ → Set FrequencyCircle}
    {ε W : ℝ} (hε : 0 < ε) (hW : 0 ≤ W)
    (h : ∀ H : ℕ, 1 ≤ H → ∀ t ∉ E H,
      ‖∑ j ∈ Finset.range H, (fourier 1 t : ℂ) ^ j • (⇑U)^[j] v‖ ≤ W * (H : ℝ) ^ (1 / 2 - ε)) :
    ν (woCarrier E)ᶜ = 0 := by
  have := hν.1
  have hstep : ∀ H : ℕ, 1 ≤ H → ν (woBad (16 * H) (E H))ᶜ ≤
      ENNReal.ofReal (64 * W ^ 2 * (H : ℝ) ^ (-(2 * ε))) := by
    intro H hH
    have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
    classical
    have hsub : (woBad (16 * H) (E H))ᶜ ⊆
        ⋃ i ∈ (Finset.range (16 * H)).filter (fun i => i ∉ woBadIdx (16 * H) (E H)),
          woArc (16 * H) i := by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := woArc_cover (N := 16 * H) (by omega) x
      simp only [mem_iUnion]
      refine ⟨i, Finset.mem_filter.mpr ⟨hi, fun hbad => hx ?_⟩, hxi⟩
      simp only [woBad, mem_iUnion]
      exact ⟨i, hbad, hxi⟩
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    have harc : ∀ i ∈ (Finset.range (16 * H)).filter (fun i => i ∉ woBadIdx (16 * H) (E H)),
        ν (woArc (16 * H) i) ≤ ENNReal.ofReal (4 * (W * (H : ℝ) ^ (1 / 2 - ε)) ^ 2 / H ^ 2) := by
      intro i hi
      rw [Finset.mem_filter, mem_woBadIdx, Finset.mem_range] at hi
      obtain ⟨hi1, hi2⟩ := hi
      push Not at hi2
      obtain ⟨x, hx, hxE⟩ := hi2 hi1
      rw [← ofReal_measureReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal (wo_arc_mass hν hH hx (h H hH (-x) hxE))
    refine (Finset.sum_le_sum harc).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard : ((((Finset.range (16 * H)).filter
        (fun i => i ∉ woBadIdx (16 * H) (E H))).card : ℕ) : ℝ) ≤ 16 * H := by
      have := Finset.card_filter_le (Finset.range (16 * H)) (fun i => i ∉ woBadIdx (16 * H) (E H))
      rw [Finset.card_range] at this
      exact_mod_cast this
    have hpow : ((H : ℝ) ^ (1 / 2 - ε)) ^ 2 = H * (H : ℝ) ^ (-(2 * ε)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hH0.le]
      nth_rewrite 2 [← Real.rpow_one (H : ℝ)]
      rw [← Real.rpow_add hH0]
      congr 1
      push_cast
      ring
    calc _ ≤ 16 * (H : ℝ) * (4 * (W * (H : ℝ) ^ (1 / 2 - ε)) ^ 2 / H ^ 2) := by gcongr
      _ = _ := by rw [mul_pow, hpow]; field_simp; ring
  have h0 : ν (limsup (fun j : ℕ => (woBad (16 * 2 ^ (j + 1)) (E (2 ^ (j + 1))))ᶜ) atTop) = 0 := by
    refine measure_limsup_atTop_eq_zero (ne_top_of_le_ne_top
      (wo_geometric_ne_top (A := 64 * W ^ 2) (x := (2 : ℝ) ^ (-(2 * ε))) (by positivity)
        (by positivity) (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))) ?_)
    refine ENNReal.tsum_le_tsum fun j => ?_
    rw [← wo_two_rpow]
    exact hstep _ Nat.one_le_two_pow
  refine measure_mono_null (fun x hx => ?_) h0
  rw [mem_compl_iff, woCarrier, mem_limsup_iff_frequently_mem, not_frequently] at hx
  rw [mem_limsup_iff_frequently_mem]
  exact hx.frequently

/-- Null sets of spectral measures pass to limits. -/
theorem wo_null_of_approx (hν : IsSpectralMeasure U v ν) {N : Set FrequencyCircle}
    (happrox : ∀ η : ℝ, 0 < η → ∃ (w : V) (τ : Measure FrequencyCircle),
      IsSpectralMeasure U w τ ∧ τ N = 0 ∧ ‖v - w‖ ^ 2 ≤ η) : ν N = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_) bot_le
  obtain ⟨w, τ, hτ, hτN, hvw⟩ := happrox ((η : ℝ) / 2) (by positivity)
  obtain ⟨σ', hσ'⟩ := MorphicInputs.herglotzIsometry_holds V U (v - w)
  have hsum : IsSpectralMeasure U ((v - w) + w) ν := by rwa [sub_add_cancel]
  have hle := hsum.le_two_add MorphicInputs.spectralDomination_holds hσ' hτ
  have h1 := Measure.le_iff'.mp hle N
  rw [Measure.smul_apply, Measure.add_apply, hτN, add_zero] at h1
  calc ν N ≤ ENNReal.ofReal 2 * σ' N := h1
    _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (‖v - w‖ ^ 2) := by gcongr; exact hσ'.measure_le N
    _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal ((η : ℝ) / 2) := by gcongr
    _ = (η : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_mul (by norm_num)]
      rw [show (2 : ℝ) * ((η : ℝ) / 2) = (η : ℝ) by ring, ENNReal.ofReal_coe_nnreal]
    _ = 0 + (η : ℝ≥0∞) := (zero_add _).symm

end Hilbert

end GelfondSarnak.Spectral
