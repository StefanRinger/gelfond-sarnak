import GelfondSarnak.Morphic.PrimitiveUnique
import GelfondSarnak.Morphic.CrossType
import GelfondSarnak.Morphic.DensityPowerProof
import GelfondSarnak.Morphic.SpectralTransportProof

/-!
# Cyclic tuples of invariant measures (proof of `d:progression-projection`, spectral part)

Paper, Appendix E, proof of `d:integral-pair`, equation `d:progression-projection`:
"On each other interval the class limits `ξ_r` are `T^{aB₂}`-invariant. Their equal mixture `ξ`
is `T^a`-invariant. Lemma d:spectral-transport with powers `a` and `aB₂` gives `ξ ≤ aν`,
`ξ_r ≤ aB₂ν`. Each density `dξ_r/dν` is fixed by `T^{aB₂}`, hence has spectral support on
its roots of unity and pairs only with `F_s`. Cauchy–Schwarz gives
`B₂⁻¹ ∑_r |∫ F dξ_r|² ≤ a ‖F_s‖₂²`."

Formalization. The class limits form a *cyclic tuple*: probabilities `ξ_r`, `r ∈ ℕ`, with
`T^a_* ξ_r = ξ_{r+1}` and `ξ_{r+B} = ξ_r` (`d:spectral-transport` in the uniquely ergodic case
is `le_smul_of_map_iterate_eq`: a `T^b`-invariant finite measure `S` satisfies
`S ≤ b S(X) ν`). The density of `ξ_r` is fixed by the Koopman operator of `T^{aB}`; an
absolutely continuous vector for `T` is absolutely continuous for `T^{aB}`
(`HasACSpectrum.of_nsmul`) and hence orthogonal to that density
(`inner_eq_zero_of_hasACSpectrum_of_eigen` with eigenvalue `1`). This is
`integral_eq_zero_of_hasACSpectrum`. With Cauchy–Schwarz (`sq_norm_integral_le`) we obtain
`∑_{r<B} |∫ F dξ_r|² ≤ a B · acDist(F)²` (`sum_sq_integral_le_of_cyclic`), where
`acDist(F)` is the distance from `F` to the absolutely continuous vectors (`‖F_s‖₂`).
-/

set_option autoImplicit false

open MeasureTheory Filter Topology ComplexConjugate
open scoped ENNReal NNReal InnerProductSpace

namespace GelfondSarnak.Morphic

noncomputable section

variable {X : Type*} [MeasurableSpace X]

/-! ### Measure-theoretic preliminaries -/

theorem map_finset_sum' {ι : Type*} (s : Finset ι) (μ : ι → Measure X) {f : X → X}
    (hf : Measurable f) : (∑ i ∈ s, μ i).map f = ∑ i ∈ s, (μ i).map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Measure.map_add _ _ hf, ih]

/-- Paper, d:spectral-transport, uniquely ergodic case: a `T^b`-invariant finite measure `S`
satisfies `S ≤ b S(X) ν` when `ν` is the only `T`-invariant probability. -/
theorem le_smul_of_map_iterate_eq {T : X → X} (hT : Measurable T) {ν : Measure X}
    [IsProbabilityMeasure ν]
    (hUE : ∀ μ : Measure X, IsProbabilityMeasure μ → μ.map T = μ → μ = ν)
    {b : ℕ} (hb : 1 ≤ b) (S : Measure X) [IsFiniteMeasure S] (hS : S.map (T^[b]) = S) :
    S ≤ ((b : ℝ≥0∞) * S Set.univ) • ν := by
  set η := ∑ t ∈ Finset.range b, S.map (T^[t]) with hη
  have hηT : η.map T = η := by
    rw [hη, map_finset_sum' _ _ hT]
    have e : ∀ t, (S.map (T^[t])).map T = S.map (T^[t + 1]) := fun t => by
      rw [Measure.map_map hT (hT.iterate t), Function.iterate_succ']
    simp_rw [e]
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun t => S.map (T^[t])), hS]
    simp
  have hηu : η Set.univ = b * S Set.univ := by
    rw [hη, Measure.coe_finsetSum, Finset.sum_apply]
    simp_rw [Measure.map_apply (hT.iterate _) MeasurableSet.univ, Set.preimage_univ]
    simp
  by_cases h0 : S Set.univ = 0
  · rw [Measure.measure_univ_eq_zero.mp h0]
    exact Measure.zero_le _
  have hc0 : η Set.univ ≠ 0 := by
    rw [hηu]; exact mul_ne_zero (by exact_mod_cast (by omega : b ≠ 0)) h0
  have hcT : η Set.univ ≠ ⊤ := by
    rw [hηu]; exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top b) (measure_ne_top S _)
  have hprob : IsProbabilityMeasure ((η Set.univ)⁻¹ • η) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hc0 hcT]⟩
  have hinv : ((η Set.univ)⁻¹ • η).map T = (η Set.univ)⁻¹ • η := by
    rw [Measure.map_smul, hηT]
    exact hT.aemeasurable
  have heq := hUE _ hprob hinv
  have hην : η = (η Set.univ) • ν := by
    rw [← heq, smul_smul, ENNReal.mul_inv_cancel hc0 hcT, one_smul]
  rw [← hηu, ← hην]
  refine Measure.le_iff'.mpr fun s => ?_
  rw [hη, Measure.coe_finsetSum, Finset.sum_apply]
  calc S s = (S.map (T^[0])) s := by simp
    _ ≤ _ := Finset.single_le_sum (f := fun t => (S.map (T^[t])) s) (fun _ _ => zero_le)
        (Finset.mem_range.mpr (by omega))

theorem rnDeriv_le_of_le_smul {ξ ν : Measure X} [IsFiniteMeasure ν] [IsFiniteMeasure ξ]
    {C : ℝ≥0∞} (hle : ξ ≤ C • ν) : ∀ᵐ z ∂ν, ξ.rnDeriv ν z ≤ C := by
  have hac : ξ ≪ ν := Measure.absolutelyContinuous_of_le_smul hle
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv ξ ν)
    fun s _ _ => ?_
  rw [Measure.setLIntegral_rnDeriv hac, setLIntegral_const]
  have := Measure.le_iff'.mp hle s
  rwa [Measure.smul_apply, smul_eq_mul] at this

/-- Cauchy–Schwarz for a probability: `|∫ g|² ≤ ∫ |g|²`. -/
theorem sq_norm_integral_le {μ : Measure X} [IsProbabilityMeasure μ] {g : X → ℂ}
    (hg : MemLp g 2 μ) : ‖∫ x, g x ∂μ‖ ^ 2 ≤ ∫ x, ‖g x‖ ^ 2 ∂μ := by
  have hi : Integrable g μ := hg.integrable one_le_two
  have hi2 : Integrable (fun x => ‖g x‖ ^ 2) μ := hg.norm.integrable_sq
  set c := ∫ x, ‖g x‖ ∂μ with hc
  have h1 : ‖∫ x, g x ∂μ‖ ≤ c := norm_integral_le_integral_norm g
  have h0 : 0 ≤ ‖∫ x, g x ∂μ‖ := norm_nonneg _
  have hvar : 0 ≤ ∫ x, (‖g x‖ - c) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have hexp : ∫ x, (‖g x‖ - c) ^ 2 ∂μ = ∫ x, ‖g x‖ ^ 2 ∂μ - c ^ 2 := by
    have : (fun x => (‖g x‖ - c) ^ 2) = fun x => ‖g x‖ ^ 2 - 2 * c * ‖g x‖ + c ^ 2 := by
      funext x; ring
    have i1 : Integrable (fun x => ‖g x‖ ^ 2 - 2 * c * ‖g x‖) μ := hi2.sub (hi.norm.const_mul _)
    rw [this, integral_add i1 (integrable_const _),
      integral_sub hi2 (hi.norm.const_mul _), integral_const_mul, integral_const]
    have hu : μ.real Set.univ = 1 := by simp
    rw [hu, ← hc]
    ring
  nlinarith

/-- The squared `L²` norm as an integral. -/
theorem norm_sq_L2 {ν : Measure X} (u : Lp ℂ 2 ν) : ‖u‖ ^ 2 = ∫ z, ‖(u : X → ℂ) z‖ ^ 2 ∂ν := by
  rw [@norm_sq_eq_re_inner ℂ, L2.inner_def]
  have e : ∀ z, ⟪(u : X → ℂ) z, (u : X → ℂ) z⟫_ℂ = ((‖(u : X → ℂ) z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  simp_rw [e]
  rw [integral_complex_ofReal]
  exact Complex.ofReal_re _

theorem hasACSpectrum_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H →ₗᵢ[ℂ] H) : HasACSpectrum U 0 :=
  ⟨0, ⟨inferInstance, fun n => by simp⟩, Measure.AbsolutelyContinuous.zero _⟩

/-! ### Densities of `T^b`-invariant measures pair to zero with absolutely continuous vectors -/

/-- Paper, proof of d:progression-projection: "Each density `dξ_r/dν` is fixed by
`T^{aB₂}`, hence has spectral support on its roots of unity and pairs only with `F_s`."
A `T^b`-invariant probability `ξ ≤ Cν` integrates every absolutely continuous vector to
zero. -/
theorem integral_eq_zero_of_hasACSpectrum {T : X → X} (hT : Measurable T) {ν : Measure X}
    [IsProbabilityMeasure ν] (hν : MeasurePreserving T ν ν) {b : ℕ} (hb : 1 ≤ b)
    (ξ : Measure X) [IsProbabilityMeasure ξ] (hξ : ξ.map (T^[b]) = ξ) {C : ℝ≥0}
    (hle : ξ ≤ (C : ℝ≥0∞) • ν) (w : Lp ℂ 2 ν) (hw : HasACSpectrum (koopman hν) w) :
    ∫ x, (w : X → ℂ) x ∂ξ = 0 := by
  have hνb : MeasurePreserving (T^[b]) ν ν := hν.iterate b
  have hξb : MeasurePreserving (T^[b]) ξ ξ := ⟨hT.iterate b, hξ⟩
  have hac : ξ ≪ ν := Measure.absolutelyContinuous_of_le_smul hle
  set ρ := ξ.rnDeriv ν with hρ
  have hρm : Measurable ρ := Measure.measurable_rnDeriv ξ ν
  have hρS : ∀ᵐ z ∂ν, ρ (T^[b] z) = ρ z := rnDeriv_comp_ae_eq hνb hξb hac
  have hρC := rnDeriv_le_of_le_smul hle
  set h : X → ℂ := fun z => ((ρ z).toReal : ℂ) with hh
  have hhm : Measurable h := Complex.measurable_ofReal.comp hρm.ennreal_toReal
  have hhb : ∀ᵐ z ∂ν, ‖h z‖ ≤ C := by
    filter_upwards [hρC] with z hz
    simp only [hh, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    have := ENNReal.toReal_mono ENNReal.coe_ne_top hz
    simpa using this
  have hhL : MemLp h 2 ν := MemLp.of_bound hhm.aestronglyMeasurable C hhb
  set hL := hhL.toLp h with hhLdef
  -- the Koopman operator of `T^b` fixes `hL`
  have hfix : koopman hνb hL = fourier 1 (0 : Circle1) • hL := by
    rw [fourier_eval_zero, one_smul]
    refine Lp.ext ?_
    have h1 := koopman_iterate_ae hνb hhL 1
    simp only [Function.iterate_one] at h1
    refine h1.trans ?_
    filter_upwards [hρS, hhL.coeFn_toLp] with z hz hz'
    simp only [Function.comp_apply, hh, hz]
    exact hz'.symm
  -- absolutely continuous spectrum for the power
  have hwm : MemLp (w : X → ℂ) 2 ν := Lp.memLp w
  have hw' : hwm.toLp (w : X → ℂ) = w := Lp.toLp_coeFn w hwm
  have hpow : ∀ n : ℕ, (⇑(koopman hνb))^[n] (hwm.toLp (w : X → ℂ)) =
      (⇑(koopman hν))^[b * n] (hwm.toLp (w : X → ℂ)) := by
    intro n
    refine Lp.ext ((koopman_iterate_ae hνb hwm n).trans
      ((koopman_iterate_ae hν hwm (b * n)).trans (Eventually.of_forall fun z => ?_)).symm)
    simp only [Function.comp_apply]
    rw [Function.iterate_mul]
  rw [hw'] at hpow
  have hwb : HasACSpectrum (koopman hνb) w := hw.of_nsmul hb hpow
  have horth : ⟪w, hL⟫_ℂ = 0 := inner_eq_zero_of_hasACSpectrum_of_eigen hwb hfix
  have horth' : ⟪hL, w⟫_ℂ = 0 := by rw [← inner_conj_symm, horth, map_zero]
  rw [L2.inner_def] at horth'
  rw [← integral_rnDeriv_smul hac, ← horth']
  refine integral_congr_ae ?_
  filter_upwards [hhL.coeFn_toLp] with z hz
  rw [hz]
  simp [hh, Complex.real_smul]
  exact mul_comm _ _

/-! ### The cyclic tuple bound -/

/-- Paper, proof of d:progression-projection (spectral part): for a cyclic tuple of
probabilities `T^a_* ξ_r = ξ_{r+1}`, `ξ_{r+B} = ξ_r`, on a uniquely ergodic system,
`∑_{r<B} |∫ F dξ_r|² ≤ a B ‖F_s‖₂²`. -/
theorem sum_sq_integral_le_of_cyclic {T : X → X} (hT : Measurable T) {ν : Measure X}
    [IsProbabilityMeasure ν] (hν : MeasurePreserving T ν ν)
    (hUE : ∀ μ : Measure X, IsProbabilityMeasure μ → μ.map T = μ → μ = ν)
    {a B : ℕ} (ha : 1 ≤ a) (hB : 1 ≤ B) (ξ : ℕ → Measure X) [hξp : ∀ r, IsProbabilityMeasure (ξ r)]
    (hcyc : ∀ r, (ξ r).map (T^[a]) = ξ (r + 1)) (hper : ∀ r, ξ (r + B) = ξ r)
    (v : Lp ℂ 2 ν) :
    ∑ r ∈ Finset.range B, ‖∫ x, (v : X → ℂ) x ∂(ξ r)‖ ^ 2 ≤
      a * B * acDist (koopman hν) v ^ 2 := by
  set S := ∑ r ∈ Finset.range B, ξ r with hSdef
  have hS : S.map (T^[a]) = S := by
    rw [hSdef, map_finset_sum' _ _ (hT.iterate a)]
    simp_rw [hcyc]
    obtain ⟨B', rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
    rw [Finset.sum_range_succ (fun r => ξ (r + 1)), Finset.sum_range_succ' (fun r => ξ r)]
    rw [show B' + 1 = 0 + (B' + 1) by omega, hper 0]
  have hSu : S Set.univ = B := by
    rw [hSdef, Measure.coe_finsetSum, Finset.sum_apply]
    simp
  have hSle : S ≤ ((a * B : ℕ) : ℝ≥0∞) • ν := by
    have := le_smul_of_map_iterate_eq hT hUE ha S hS
    rwa [hSu, ← Nat.cast_mul] at this
  have hξle : ∀ r ∈ Finset.range B, ξ r ≤ (((a * B : ℕ) : ℝ≥0) : ℝ≥0∞) • ν := by
    intro r hr
    refine le_trans (Measure.le_iff'.mpr fun s => ?_) (by simpa using hSle)
    rw [hSdef, Measure.coe_finsetSum, Finset.sum_apply]
    exact Finset.single_le_sum (f := fun r => ξ r s) (fun _ _ => zero_le) hr
  have hinv : ∀ r k, (ξ r).map (T^[a * k]) = ξ (r + k) := by
    intro r k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [show a * (k + 1) = a + a * k by ring, Function.iterate_add,
          ← Measure.map_map (hT.iterate a) (hT.iterate _), ih, hcyc]
        rfl
  have hinvB : ∀ r, (ξ r).map (T^[a * B]) = ξ r := fun r => by rw [hinv, hper]
  have hab : 1 ≤ a * B := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  -- the bound for every absolutely continuous `w`
  have key : ∀ w ∈ {w : Lp ℂ 2 ν | HasACSpectrum (koopman hν) w},
      ∑ r ∈ Finset.range B, ‖∫ x, (v : X → ℂ) x ∂(ξ r)‖ ^ 2 ≤ a * B * dist v w ^ 2 := by
    intro w hw
    set g : X → ℂ := fun x => (v : X → ℂ) x - (w : X → ℂ) x with hg
    have hgν : MemLp g 2 ν := (Lp.memLp v).sub (Lp.memLp w)
    have hKt : ((a * B : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hgξ : ∀ r ∈ Finset.range B, MemLp g 2 (ξ r) := fun r hr =>
      hgν.of_measure_le_smul ENNReal.coe_ne_top (hξle r hr)
    have h1 : ∀ r ∈ Finset.range B, ‖∫ x, (v : X → ℂ) x ∂(ξ r)‖ ^ 2 ≤
        ∫ x, ‖g x‖ ^ 2 ∂(ξ r) := by
      intro r hr
      have hvξ : Integrable (v : X → ℂ) (ξ r) :=
        ((Lp.memLp v).of_measure_le_smul ENNReal.coe_ne_top (hξle r hr)).integrable one_le_two
      have hwξ : Integrable (w : X → ℂ) (ξ r) :=
        ((Lp.memLp w).of_measure_le_smul ENNReal.coe_ne_top (hξle r hr)).integrable one_le_two
      have h0 := integral_eq_zero_of_hasACSpectrum hT hν hab (ξ r) (hinvB r) (hξle r hr) w hw
      have : ∫ x, (v : X → ℂ) x ∂(ξ r) = ∫ x, g x ∂(ξ r) := by
        rw [hg, integral_sub hvξ hwξ, h0, sub_zero]
      rw [this]
      exact sq_norm_integral_le (hgξ r hr)
    have hint : ∀ r ∈ Finset.range B, Integrable (fun x => ‖g x‖ ^ 2) (ξ r) := fun r hr =>
      (hgξ r hr).norm.integrable_sq
    have h2 : ∑ r ∈ Finset.range B, ∫ x, ‖g x‖ ^ 2 ∂(ξ r) = ∫ x, ‖g x‖ ^ 2 ∂S := by
      rw [hSdef, integral_finsetSum_measure hint]
    have h3 : ∫ x, ‖g x‖ ^ 2 ∂S ≤ ∫ x, ‖g x‖ ^ 2 ∂(((a * B : ℕ) : ℝ≥0∞) • ν) :=
      integral_mono_measure hSle (Eventually.of_forall fun x => sq_nonneg _)
        (hgν.norm.integrable_sq.smul_measure hKt)
    have h4 : ∫ x, ‖g x‖ ^ 2 ∂(((a * B : ℕ) : ℝ≥0∞) • ν) = a * B * dist v w ^ 2 := by
      rw [integral_smul_measure, dist_eq_norm, norm_sq_L2]
      have : ∫ z, ‖((v - w : Lp ℂ 2 ν) : X → ℂ) z‖ ^ 2 ∂ν = ∫ x, ‖g x‖ ^ 2 ∂ν := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub v w] with z hz
        rw [hz]
        rfl
      rw [this]
      simp
    calc ∑ r ∈ Finset.range B, ‖∫ x, (v : X → ℂ) x ∂(ξ r)‖ ^ 2
        ≤ ∑ r ∈ Finset.range B, ∫ x, ‖g x‖ ^ 2 ∂(ξ r) := Finset.sum_le_sum h1
      _ ≤ a * B * dist v w ^ 2 := by rw [h2]; exact h3.trans_eq h4
  -- pass to the infimum over the absolutely continuous vectors
  set Ssum := ∑ r ∈ Finset.range B, ‖∫ x, (v : X → ℂ) x ∂(ξ r)‖ ^ 2 with hSsum
  have hab' : (0 : ℝ) < a * B := by
    have : (1 : ℝ) ≤ a * B := by exact_mod_cast hab
    linarith
  have hSsum0 : 0 ≤ Ssum := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set d := Real.sqrt (Ssum / (a * B)) with hd
  have hdle : d ≤ acDist (koopman hν) v := by
    refine (Metric.le_infDist ⟨0, hasACSpectrum_zero _⟩).mpr fun w hw => ?_
    rw [hd, Real.sqrt_le_left (dist_nonneg)]
    · rw [div_le_iff₀ hab']
      have := key w hw
      linarith
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hdsq : d ^ 2 = Ssum / (a * B) := Real.sq_sqrt (div_nonneg hSsum0 hab'.le)
  have : Ssum = a * B * d ^ 2 := by rw [hdsq]; field_simp
  rw [this]
  have := pow_le_pow_left₀ hd0 hdle 2
  exact mul_le_mul_of_nonneg_left this hab'.le

end

end GelfondSarnak.Morphic
