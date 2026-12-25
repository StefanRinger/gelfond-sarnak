import GelfondSarnak.SpectralGap.WordSpectral
import GelfondSarnak.SpectralGap.WordFamily

/-!
# The common carrier for the two output subshifts

Paper: e:carrier. Bounded continuous functions composed with window projections are cylinder
functions and are dense in `L²` of every invariant probability. In the two-sided system the window
is shifted to `[0, l)`; this does not change the spectral measure.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory Filter Topology Set
open scoped BigOperators ENNReal NNReal ComplexConjugate InnerProductSpace BoundedContinuousFunction

open GelfondSarnak.Morphic (IsSpectralMeasure)

section General

variable {X : Type} [MeasurableSpace X]

theorem wo_norm_toLp_sq {μ : Measure X} {g : X → ℂ} (hg : MemLp g 2 μ) :
    ‖hg.toLp g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := by
  have h := wo_correlation_eq (MeasurePreserving.id μ) hg 0
  simp only [Function.iterate_zero, id_eq] at h
  rw [inner_self_eq_norm_sq_to_K] at h
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  push_cast
  refine Eq.trans h (integral_congr_ae (Eventually.of_forall fun x => ?_))
  exact Complex.mul_conj' _

/-- Approximation in `L²` by continuous functions of finite windows. -/
theorem wo_window_dense [TopologicalSpace X] [NormalSpace X] [BorelSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] [μ.WeaklyRegular] {p : ℕ → X → X} (hp : ∀ n, Measurable (p n))
    (hlim : ∀ x, Tendsto (fun n => p n x) atTop (𝓝 x)) {f : X → ℂ} (hf : MemLp f 2 μ) {η : ℝ}
    (hη : 0 < η) : ∃ (h : X →ᵇ ℂ) (n : ℕ) (hg : MemLp (fun x => h (p n x)) 2 μ),
      ‖hf.toLp f - hg.toLp _‖ ^ 2 ≤ η := by
  obtain ⟨h, hh, hhm⟩ := hf.exists_boundedContinuous_eLpNorm_sub_le ENNReal.ofNat_ne_top
    (ε := ENNReal.ofReal (Real.sqrt η / 2)) (by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity)
  have hmeas : ∀ n, Measurable fun x => h (p n x) := fun n => h.continuous.measurable.comp (hp n)
  have hg : ∀ n, MemLp (fun x => h (p n x)) 2 μ := fun n =>
    MemLp.of_bound (hmeas n).aestronglyMeasurable ‖h‖ (Eventually.of_forall fun x =>
      h.norm_coe_le_norm _)
  have hconv : Tendsto (fun n => ∫ x, ‖h x - h (p n x)‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun n x => ‖h x - h (p n x)‖ ^ 2) (f := fun _ => (0 : ℝ))
      (fun _ => (‖h‖ + ‖h‖) ^ 2)
      (fun n => ((h.continuous.measurable.sub (hmeas n)).norm.pow_const 2).aestronglyMeasurable)
      (integrable_const _)
      (fun n => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
          (add_le_add (h.norm_coe_le_norm _) (h.norm_coe_le_norm _))) 2)
      (Eventually.of_forall fun x => by
        have h1 := ((h.continuous.tendsto x).comp (hlim x)).const_sub (h x)
        have h2 := (h1.norm).pow 2
        simpa using h2)
    simpa using this
  obtain ⟨n, hn⟩ := (hconv.eventually (gt_mem_nhds (show (0 : ℝ) < η / 4 by positivity))).exists
  refine ⟨h, n, hg n, ?_⟩
  have h1 : ‖hf.toLp f - hhm.toLp _‖ ≤ Real.sqrt η / 2 := by
    rw [← MemLp.toLp_sub, Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hh
  have h2 : ‖hhm.toLp _ - (hg n).toLp _‖ ^ 2 ≤ η / 4 := by
    rw [← MemLp.toLp_sub, wo_norm_toLp_sq]
    exact hn.le
  have h3 : ‖hf.toLp f - hhm.toLp _‖ ^ 2 ≤ η / 4 := by
    calc _ ≤ (Real.sqrt η / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = η / 4 := by rw [div_pow, Real.sq_sqrt hη.le]; norm_num
  have h4 := norm_add_le (hf.toLp f - hhm.toLp _) (hhm.toLp _ - (hg n).toLp _)
  rw [sub_add_sub_cancel] at h4
  have h5 := pow_le_pow_left₀ (norm_nonneg _) h4 2
  nlinarith [sq_nonneg (‖hf.toLp f - hhm.toLp _‖ - ‖hhm.toLp _ - (hg n).toLp _‖)]

/-- Paper: e:carrier, for a system whose window functions have small exponential sums. -/
theorem wo_commonCarrier [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X]
    [BorelSpace X] {T : X → X} {S : Set X} {E : ℕ → Set FrequencyCircle} {ε : ℝ} (hε : 0 < ε)
    {p : ℕ → X → X} (hp : ∀ n, Measurable (p n))
    (hlim : ∀ x, Tendsto (fun n => p n x) atTop (𝓝 x)) (m : ℕ → ℕ)
    (hb : ∀ (h : X →ᵇ ℂ) (n : ℕ), ∃ W : ℝ, 0 ≤ W ∧ ∀ x ∈ S, ∀ H : ℕ, 1 ≤ H → ∀ t ∉ E H,
      ‖∑ j ∈ Finset.range H, h (p n ((T^[m n]) ((T^[j]) x))) * (fourier 1 t : ℂ) ^ j‖ ≤
        W * (H : ℝ) ^ (1 / 2 - ε)) :
    IsCommonSpectralCarrier S T (woCarrier E) := by
  intro μ hμ hS hT
  let _ := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  refine ⟨fun f hf => ?_, fun f hf ν hν => ?_⟩
  · obtain ⟨ν, hν⟩ := MorphicInputs.herglotzIsometry_holds _ (woKoopman hT) (hf.toLp f)
    exact ⟨ν, (isCorrelationSpectralMeasure_iff hT hf ν).mpr hν⟩
  · rw [isCorrelationSpectralMeasure_iff hT hf] at hν
    refine wo_null_of_approx hν fun η hη => ?_
    obtain ⟨h, n, hg, hle⟩ := wo_window_dense hp hlim hf hη
    obtain ⟨τ, hτ⟩ := MorphicInputs.herglotzIsometry_holds _ (woKoopman hT) (hg.toLp _)
    refine ⟨_, τ, hτ, ?_, hle⟩
    have hτ' : IsSpectralMeasure (woKoopman hT)
        ((⇑(woKoopman hT))^[m n] (hg.toLp _)) τ := by
      refine ⟨hτ.1, fun k => ?_⟩
      rw [hτ.2 k, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply,
        Morphic.inner_iterate_iterate_same]
    rw [woKoopman_iterate] at hτ'
    obtain ⟨W, hW, hWb⟩ := hb h n
    refine wo_carrier_of_bound hτ' hε hW fun H hH t ht => ?_
    refine wo_orbit_norm_le hT _ H _ (by positivity) ?_
    have hSae : ∀ᵐ x ∂μ, x ∈ S := hS
    filter_upwards [hSae] with x hx
    exact hWb x hx H hH t ht

end General

variable {d b : ℕ}

theorem shiftOne_iterate (x : ℕ → Fin b) (n k : ℕ) : (shiftOne^[n]) x k = x (n + k) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', shiftOne, ih]
    congr 1
    omega

theorem shiftTwo_iterate (x : ℤ → Fin b) (n : ℕ) (k : ℤ) : (shiftTwo^[n]) x k = x (n + k) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', shiftTwo, ih]
    congr 1
    push_cast
    ring

/-- Scaling of the bound for one-bounded tables to all bounded tables. -/
theorem wo_scaled_bound {S : Set (ℕ → ℂ)} {l H : ℕ} {z : ℂ} {R N : ℝ} (hN : 0 < N)
    {c : ((Fin l → Fin b) → ℂ) → ℕ → ℂ} (hc : ∀ F, (∀ w, ‖F w‖ ≤ 1) → c F ∈ S)
    (hlin : ∀ F j, c (fun w => (N : ℂ)⁻¹ * F w) j = (N : ℂ)⁻¹ * c F j)
    (hS : ∀ c ∈ S, ‖∑ j ∈ Finset.range H, c j * z ^ j‖ ≤ R) (F : (Fin l → Fin b) → ℂ)
    (hF : ∀ w, ‖F w‖ ≤ N) : ‖∑ j ∈ Finset.range H, c F j * z ^ j‖ ≤ N * R := by
  have h1 := hS _ (hc (fun w => (N : ℂ)⁻¹ * F w) fun w => by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hN.le, inv_mul_le_iff₀ hN,
      mul_one]
    exact hF w)
  have h2 : ∑ j ∈ Finset.range H, c F j * z ^ j =
      N * ∑ j ∈ Finset.range H, c (fun w => (N : ℂ)⁻¹ * F w) j * z ^ j := by
    have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hlin]
    field_simp
  rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg hN.le]
  gcongr

section Output

variable {σ : Substitution (Fin d)} {π : WordOutput d b} {E : ℕ → Set FrequencyCircle} {ε M : ℝ}

/-- Paper: e:carrier, one-sided. -/
theorem wo_carrier_one (hε : 0 < ε) (hM : 0 ≤ M)
    (hb : ∀ H l : ℕ, 1 ≤ H → 1 ≤ l → ∀ t ∉ E H, ∀ c, WoAdmissible (outputLanguage σ π) l c →
        ‖∑ j ∈ Finset.range H, c j * (fourier 1 t : ℂ) ^ j‖ ≤ M * l * (H : ℝ) ^ (1 / 2 - ε)) :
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
    rw [if_pos hn]
  · refine ⟨(‖h‖ + 1) * (M * (n + 1 : ℕ)), by positivity, fun x hx H hH t ht => ?_⟩
    have hs := wo_scaled_bound (l := n + 1) (H := H) (z := (fourier 1 t : ℂ))
      (N := ‖h‖ + 1) (by positivity) (c := woCoeffOne x 0 (n + 1))
      (fun F hF => woCoeffOne_admissible hx 0 hF) (fun F j => rfl)
      (hb H (n + 1) hH (by omega) t ht)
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

/-- Paper: e:carrier, two-sided. -/
theorem wo_carrier_two (hε : 0 < ε) (hM : 0 ≤ M)
    (hb : ∀ H l : ℕ, 1 ≤ H → 1 ≤ l → ∀ t ∉ E H, ∀ c, WoAdmissible (outputLanguage σ π) l c →
        ‖∑ j ∈ Finset.range H, c j * (fourier 1 t : ℂ) ^ j‖ ≤ M * l * (H : ℝ) ^ (1 / 2 - ε)) :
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
    rw [if_pos (by omega)]
  · refine ⟨(‖h‖ + 1) * (M * (2 * n + 1 : ℕ)), by positivity, fun x hx H hH t ht => ?_⟩
    have hs := wo_scaled_bound (l := 2 * n + 1) (H := H) (z := (fourier 1 t : ℂ))
      (N := ‖h‖ + 1) (by positivity) (c := woCoeffTwo x 0 (2 * n + 1))
      (fun F hF => woCoeffTwo_admissible hx 0 hF) (fun F j => rfl)
      (hb H (2 * n + 1) hH (by omega) t ht)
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

end Output

end GelfondSarnak.Spectral
