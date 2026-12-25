import GelfondSarnak.Morphic.RationalPairingLimits
import GelfondSarnak.Morphic.PointLimits
import GelfondSarnak.Morphic.Extraction

/-!
# The common extension with height, residues and phase

Paper, proof of Proposition d:rational-pairing: "Pass to limiting interval endpoints divided by
`N_j` and to a common extension of the joint model and the model of Lemma d:height-projection."

* `exists_hrzLimit`: along a subsequence, the joint samples together with height `n/N_j`, the
  residues `e(n/(q+1))` and the phase `n^{it_j}` have a joint empirical limit on the windows
  (compactness, Prokhorov).
* `IsHRZLimit.measurePreserving_step`: if `t_j = o(N_j)`, the limit is invariant under the step
  that advances the joint system and the residues and fixes height and phase ("before the limit
  height changes by `1/N_j`", and the phase by `|t_j| log(1 + 1/n) ≤ |t_j|/(δN_j)` for `n ≥ δN_j`;
  the remaining proportion is `O(δ)`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology BoundedContinuousFunction
open scoped BigOperators NNReal

variable {P : MorphicPresentation}

/-! ### Empirical measures of the extended samples -/

/-- The empirical measure of the extended samples on the window `I_{σ(j)}`. -/
def hrzEmpirical (d : EmpiricalData P) (σ : ℕ → ℕ) (t : ℕ → ℝ) (j : ℕ) :
    Measure (P.JointPoint × HRZ) :=
  ((d.window (σ j)).card : ENNReal)⁻¹ • ∑ n ∈ d.window (σ j), Measure.dirac (hrzSample d σ t j n)

theorem hrzEmpirical_univ_le (d : EmpiricalData P) (σ : ℕ → ℕ) (t : ℕ → ℝ) (j : ℕ) :
    hrzEmpirical d σ t j Set.univ ≤ 1 := by
  rcases (d.window (σ j)).eq_empty_or_nonempty with h | h
  · simp [hrzEmpirical, h]
  · simp only [hrzEmpirical, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, nsmul_eq_mul, mul_one,
      smul_eq_mul]
    rw [ENNReal.inv_mul_cancel (by exact_mod_cast h.card_pos.ne') (ENNReal.natCast_ne_top _)]

theorem integral_hrzEmpirical (d : EmpiricalData P) (σ : ℕ → ℕ) (t : ℕ → ℝ) (j : ℕ)
    (f : (P.JointPoint × HRZ) →ᵇ ℂ) :
    ∫ z, f z ∂(hrzEmpirical d σ t j) =
      ((d.window (σ j)).card : ℂ)⁻¹ * ∑ n ∈ d.window (σ j), f (hrzSample d σ t j n) := by
  rw [hrzEmpirical, integral_smul_measure, integral_finsetSum_measure
    (fun n _ => (f.integrable _))]
  simp only [integral_dirac' _ _ f.continuous.stronglyMeasurable]
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul]
  push_cast
  rfl

theorem hrzEmpirical_compl (d : EmpiricalData P) (σ : ℕ → ℕ) (t : ℕ → ℝ) (j : ℕ)
    {K : Set (P.JointPoint × HRZ)} (hK : MeasurableSet K)
    (hmem : ∀ n ∈ d.window (σ j), hrzSample d σ t j n ∈ K) : hrzEmpirical d σ t j Kᶜ = 0 := by
  simp only [hrzEmpirical, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_zero fun n hn => ?_, mul_zero]
  rw [Measure.dirac_apply' _ hK.compl]
  exact Set.indicator_of_notMem (fun h : hrzSample d σ t j n ∈ Kᶜ => h (hmem n hn)) _

/-! ### The compact box -/

/-- Tag zero, weights in the ball of radius `C`, height in `[0, 2]`, residues and phase in the
closed unit disc. -/
def hrzBox (P : MorphicPresentation) (C : ℝ) : Set (P.JointPoint × HRZ) :=
  (((Set.univ : Set P.OrbitClosure) ×ˢ ({0} : Set ℂ)) ×ˢ weightBall C) ×ˢ
    (Set.Icc (0 : ℝ) 2 ×ˢ (Set.univ.pi fun _ : ℕ => Metric.closedBall (0 : ℂ) 1) ×ˢ
      Metric.closedBall (0 : ℂ) 1)

theorem isCompact_hrzBox (C : ℝ) : IsCompact (hrzBox P C) :=
  ((isCompact_univ.prod isCompact_singleton).prod (isCompact_weightBall C)).prod
    (isCompact_Icc.prod ((isCompact_univ_pi fun _ => isCompact_closedBall _ _).prod
      (isCompact_closedBall _ _)))

theorem sample_eq_of_hpt {D : ℕ} {d : EmpiricalData P} {base : ℕ → P.OrbitClosure}
    (hpt : ∀ j n, d.point j n = (P.orbitShift^[D * n] (base j), 0)) (j n : ℕ) :
    P.jointStep D (d.sample j n) = d.sample j (n + 1) := by
  simp only [EmpiricalData.sample, MorphicPresentation.jointStep, MorphicPresentation.sysStep,
    hpt, shift2_weightPoint]
  congr 2
  rw [← Function.iterate_add_apply, show D + D * n = D * (n + 1) by ring]

theorem hrzSample_mem_hrzBox {D : ℕ} {d : EmpiricalData P} {base : ℕ → P.OrbitClosure}
    (hpt : ∀ j n, d.point j n = (P.orbitShift^[D * n] (base j), 0)) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ j n, ‖d.weight j n‖ ≤ C) (σ : ℕ → ℕ) (t : ℕ → ℝ) {j n : ℕ}
    (hN : 1 ≤ d.N (σ j)) (hn : n ≤ 2 * d.N (σ j)) : hrzSample d σ t j n ∈ hrzBox P C := by
  have hNpos : (0 : ℝ) < d.N (σ j) := by exact_mod_cast hN
  refine ⟨⟨⟨Set.mem_univ _, ?_⟩, weightPoint_mem_weightBall hC0 (hC (σ j)) n⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · show (d.point (σ j) n).2 ∈ ({0} : Set ℂ)
    rw [hpt]; rfl
  · show (0 : ℝ) ≤ (n : ℝ) / d.N (σ j)
    positivity
  · show (n : ℝ) / d.N (σ j) ≤ 2
    rw [div_le_iff₀ hNpos]
    exact_mod_cast hn
  · intro q _
    show rootQ (q + 1) ^ n ∈ Metric.closedBall (0 : ℂ) 1
    rw [mem_closedBall_zero_iff, norm_pow, norm_rootQ, one_pow]
  · show Complex.exp (((t j * Real.log n : ℝ) : ℂ) * Complex.I) ∈ Metric.closedBall (0 : ℂ) 1
    rw [mem_closedBall_zero_iff, Complex.norm_exp_ofReal_mul_I]

/-! ### Existence along a subsequence -/

/-- Paper, proof of Proposition d:rational-pairing: the joint samples with height, residues and
phase have a joint empirical limit along a subsequence. -/
theorem exists_hrzLimit {D : ℕ} {d : EmpiricalData P} (hst : d.Standing)
    {base : ℕ → P.OrbitClosure} (hpt : ∀ j n, d.point j n = (P.orbitShift^[D * n] (base j), 0))
    {σ : ℕ → ℕ} (hσ : StrictMono σ) (t : ℕ → ℝ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ ξ' : Measure (P.JointPoint × HRZ),
      IsHRZLimit d (σ ∘ ψ) (t ∘ ψ) ξ' := by
  obtain ⟨C, hC⟩ := hst.weight_bounded
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hC' : ∀ j n, ‖d.weight j n‖ ≤ max C 0 := fun j n => (hC j n).trans (le_max_left _ _)
  obtain ⟨c, hc, hwf⟩ := window_facts hst hσ
  -- move the index set to where the windows are nonempty
  obtain ⟨j₀, hj₀⟩ := Filter.eventually_atTop.mp hwf
  set σ₀ : ℕ → ℕ := fun j => σ (j + j₀) with hσ₀
  set t₀ : ℕ → ℝ := fun j => t (j + j₀) with ht₀
  have hmem : ∀ j, ∀ n ∈ d.window (σ₀ j), hrzSample d σ₀ t₀ j n ∈ hrzBox P (max C 0) := by
    intro j n hn
    obtain ⟨-, hN, -⟩ := hj₀ (j + j₀) (by omega)
    refine hrzSample_mem_hrzBox hpt hC0 hC' σ₀ t₀ hN ?_
    have := (Finset.mem_Icc.mp hn).2
    have := hst.hi_le_N (σ₀ j)
    omega
  obtain ⟨φ, hφ, τ, hτ, hlim⟩ := exists_subseq_tendsto_finiteMeasure (isCompact_hrzBox (max C 0))
    (fun j => hrzEmpirical d σ₀ t₀ j) (fun j => hrzEmpirical_univ_le _ _ _ _)
    (fun j => hrzEmpirical_compl _ _ _ _ (isCompact_hrzBox _).isClosed.measurableSet (hmem j))
  refine ⟨fun j => φ j + j₀, fun a b hab => by simpa using hφ hab, τ, ⟨?_⟩, fun f => ?_⟩
  · -- total mass one
    have h1 := hlim (BoundedContinuousFunction.const _ (1 : ℂ))
    have hone : ∀ j, ∫ z, (BoundedContinuousFunction.const (P.JointPoint × HRZ) (1 : ℂ)) z
        ∂(hrzEmpirical d σ₀ t₀ (φ j)) = 1 := by
      intro j
      rw [integral_hrzEmpirical]
      obtain ⟨hcard, hN, hle⟩ := hj₀ (φ j + j₀) (by omega)
      have hne : (d.window (σ₀ (φ j))).Nonempty := by
        rw [EmpiricalData.window]
        exact Finset.nonempty_Icc.mpr hle
      simp only [BoundedContinuousFunction.const_apply, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ (by exact_mod_cast hne.card_pos.ne')
    simp only [hone] at h1
    have h2 := tendsto_nhds_unique h1 tendsto_const_nhds
    rw [BoundedContinuousFunction.const_apply, integral_const, Complex.real_smul, mul_one] at h2
    have h3 : (τ Set.univ).toReal = 1 := by
      rw [← measureReal_def]
      exact_mod_cast h2
    rw [← ENNReal.ofReal_toReal (measure_ne_top τ Set.univ), h3, ENNReal.ofReal_one]
  · refine (hlim f).congr fun j => ?_
    rw [integral_hrzEmpirical]
    rfl

/-! ### Invariance -/

/-- Entourages of a product contain the products of entourages. -/
theorem exists_mem_uniformity_prod {α β : Type*} [UniformSpace α] [UniformSpace β]
    {U : Set ((α × β) × (α × β))} (hU : U ∈ uniformity (α × β)) :
    ∃ U₁ ∈ uniformity α, ∃ U₂ ∈ uniformity β,
      ∀ a b : α × β, (a.1, b.1) ∈ U₁ → (a.2, b.2) ∈ U₂ → (a, b) ∈ U := by
  rw [uniformity_prod, Filter.mem_inf_iff] at hU
  obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := hU
  obtain ⟨V₁, hV₁, hsub₁⟩ := Filter.mem_comap.mp ht₁
  obtain ⟨V₂, hV₂, hsub₂⟩ := Filter.mem_comap.mp ht₂
  exact ⟨V₁, hV₁, V₂, hV₂, fun a b h1 h2 => ⟨hsub₁ h1, hsub₂ h2⟩⟩

/-- Entourages of `JointPoint × HRZ` contain all pairs with equal joint and residue components and
close height and phase. -/
theorem exists_delta_of_mem_uniformity_hrz {U : Set ((P.JointPoint × HRZ) × (P.JointPoint × HRZ))}
    (hU : U ∈ uniformity (P.JointPoint × HRZ)) :
    ∃ δ > 0, ∀ a b : P.JointPoint × HRZ, a.1 = b.1 → |a.2.1 - b.2.1| < δ →
      a.2.2.1 = b.2.2.1 → ‖a.2.2.2 - b.2.2.2‖ < δ → (a, b) ∈ U := by
  obtain ⟨U₁, hU₁, U₂, hU₂, hU⟩ := exists_mem_uniformity_prod hU
  obtain ⟨V₁, hV₁, V₂, hV₂, hV⟩ := exists_mem_uniformity_prod hU₂
  obtain ⟨W₁, hW₁, W₂, hW₂, hW⟩ := exists_mem_uniformity_prod hV₂
  obtain ⟨δ₁, hδ₁, hδ₁V⟩ := Metric.mem_uniformity_dist.mp hV₁
  obtain ⟨δ₂, hδ₂, hδ₂W⟩ := Metric.mem_uniformity_dist.mp hW₂
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun a b h1 h2 h3 h4 => hU a b ?_ ?_⟩
  · rw [h1]; exact refl_mem_uniformity hU₁
  · refine hV _ _ (hδ₁V ?_) (hW _ _ ?_ (hδ₂W ?_))
    · rw [Real.dist_eq]; exact h2.trans_le (min_le_left _ _)
    · show (a.2.2.1, b.2.2.1) ∈ W₁
      rw [h3]; exact refl_mem_uniformity hW₁
    · rw [dist_eq_norm]; exact h4.trans_le (min_le_right _ _)

theorem continuous_hrzStep (D : ℕ) : Continuous (hrzStep P D) := by
  unfold hrzStep
  refine ((P.continuous_jointStep D).comp continuous_fst).prodMk
    ((continuous_fst.comp continuous_snd).prodMk
      ((continuous_pi fun q => ((continuous_apply q).comp
        (continuous_fst.comp (continuous_snd.comp continuous_snd))).mul continuous_const).prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_snd))))

/-- `|n^{it} − (n+1)^{it}| ≤ |t|/n`. -/
theorem norm_phase_succ_sub_le (t : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ‖Complex.exp (((t * Real.log n : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((t * Real.log (n + 1 : ℕ) : ℝ) : ℂ) * Complex.I)‖ ≤ |t| / n := by
  refine (norm_exp_sub_exp_le _ _).trans ?_
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : Real.log ((n + 1 : ℕ) : ℝ) - Real.log n ≤ 1 / n := by
    rw [← Real.log_div (by positivity) hn0.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
    push_cast
    field_simp
    ring
  have hlog0 : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log n := by
    rw [sub_nonneg]
    exact Real.log_le_log hn0 (by push_cast; linarith)
  rw [← mul_sub, abs_mul, abs_sub_comm, abs_of_nonneg hlog0, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left hlog (abs_nonneg _)

theorem hrzStep_mem_hrzBox {D : ℕ} {C : ℝ} {z : P.JointPoint × HRZ} (hz : z ∈ hrzBox P C) :
    hrzStep P D z ∈ hrzBox P C := by
  obtain ⟨⟨⟨-, h0⟩, hw⟩, hx, hr, hZ⟩ := hz
  refine ⟨⟨⟨Set.mem_univ _, h0⟩, fun k => hw (k + 1)⟩, hx, fun q _ => ?_, hZ⟩
  have := hr q (Set.mem_univ _)
  rw [mem_closedBall_zero_iff] at this ⊢
  show ‖z.2.2.1 q * rootQ (q + 1)‖ ≤ 1
  rw [norm_mul, norm_rootQ, mul_one]
  exact this

theorem sum_Icc_sub_telescope (g : ℕ → ℂ) {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Finset.Icc a b, (g (n + 1) - g n) = g (b + 1) - g a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    ring

/-- At most `δN` integers `n ≥ 1` lie below `δN`. -/
theorem card_filter_lt_le (W : Finset ℕ) (hW : ∀ n ∈ W, 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    ((W.filter fun n : ℕ => ¬ x ≤ n).card : ℝ) ≤ x := by
  have hsub : W.filter (fun n : ℕ => ¬ x ≤ n) ⊆ Finset.Icc 1 ⌊x⌋₊ := by
    intro n hn
    obtain ⟨hnW, hlt⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_Icc.mpr ⟨hW n hnW, Nat.le_floor (not_le.mp hlt).le⟩
  have h1 := Finset.card_le_card hsub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
  exact (Nat.cast_le.mpr h1).trans (Nat.floor_le hx)

/-- Paper, proof of Proposition d:rational-pairing: if `t_j = o(N_j)`, the extension is invariant
under the step that advances the joint system and the residues and fixes height and phase. -/
theorem IsHRZLimit.measurePreserving_step {D : ℕ} {d : EmpiricalData P} (hst : d.Standing)
    {base : ℕ → P.OrbitClosure} (hpt : ∀ j n, d.point j n = (P.orbitShift^[D * n] (base j), 0))
    {σ : ℕ → ℕ} (hσ : StrictMono σ) {t : ℕ → ℝ}
    (htN : Tendsto (fun j => t j / d.N (σ j)) atTop (𝓝 0)) {ξ' : Measure (P.JointPoint × HRZ)}
    (h : IsHRZLimit d σ t ξ') : MeasurePreserving (hrzStep P D) ξ' ξ' := by
  haveI := h.1
  refine measurePreserving_of_forall_integral_comp_eq (continuous_hrzStep D) fun f => ?_
  set f' : (P.JointPoint × HRZ) →ᵇ ℂ :=
    f.compContinuous ⟨hrzStep P D, continuous_hrzStep D⟩ with hf'
  obtain ⟨avg, havg⟩ : ∃ avg : ((P.JointPoint × HRZ) →ᵇ ℂ) → ℕ → ℂ, ∀ F j,
      avg F j = ((d.window (σ j)).card : ℂ)⁻¹ *
        ∑ n ∈ d.window (σ j), F (hrzSample d σ t j n) := ⟨_, fun _ _ => rfl⟩
  have h1 : Tendsto (avg f') atTop (𝓝 (∫ z, f' z ∂ξ')) :=
    (h.2 f').congr fun j => (havg f' j).symm
  have h2 : Tendsto (avg f) atTop (𝓝 (∫ z, f z ∂ξ')) := (h.2 f).congr fun j => (havg f j).symm
  obtain ⟨C, hC⟩ := hst.weight_bounded
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hC' : ∀ j n, ‖d.weight j n‖ ≤ max C 0 := fun j n => (hC j n).trans (le_max_left _ _)
  have hwin : ∀ j n, n ∈ d.window (σ j) → 1 ≤ n ∧ n ≤ d.N (σ j) := by
    intro j n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
    exact ⟨(hst.one_le_lo _).trans h1, h2.trans (hst.hi_le_N _)⟩
  have hNσ : Tendsto (fun j => d.N (σ j)) atTop atTop := hst.tendsto_N.comp hσ.tendsto_atTop
  have key : ∀ ε > 0, ∀ᶠ j in atTop, ‖avg f' j - avg f j‖ ≤ ε := by
    intro ε hε
    obtain ⟨c, hc, hwf⟩ := window_facts hst hσ
    set M := ‖f‖ with hM
    have hM0 : 0 ≤ M := norm_nonneg _
    obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = ε * c / (8 * (M + 1)) := ⟨_, rfl⟩
    have hδ : 0 < δ := by rw [hδdef]; positivity
    have hδM : 8 * (M + 1) * δ = ε * c := by rw [hδdef]; field_simp
    have hclose := eventually_norm_sub_le_of_uniform (isCompact_hrzBox (P := P) (max C 0)) f
      (W := fun j => (d.window (σ j)).filter (fun n : ℕ => δ * d.N (σ j) ≤ n))
      (x := fun j n => hrzStep P D (hrzSample d σ t j n))
      (y := fun j n => hrzSample d σ t j (n + 1)) ?_ ?_ ?_ (ε / 4) (by positivity)
    rotate_left
    · intro j n hn
      obtain ⟨hn1, hnN⟩ := hwin j n (Finset.mem_filter.mp hn).1
      exact hrzStep_mem_hrzBox (hrzSample_mem_hrzBox hpt hC0 hC' σ t (by omega) (by omega))
    · intro j n hn
      obtain ⟨hn1, hnN⟩ := hwin j n (Finset.mem_filter.mp hn).1
      exact hrzSample_mem_hrzBox hpt hC0 hC' σ t (by omega) (by omega)
    · intro U hU
      obtain ⟨δ₀, hδ₀, hU'⟩ := exists_delta_of_mem_uniformity_hrz hU
      have hNt : Tendsto (fun j => (1 : ℝ) / d.N (σ j)) atTop (𝓝 0) :=
        tendsto_one_div_atTop_nhds_zero_nat.comp hNσ
      have htN' : Tendsto (fun j => |t j / d.N (σ j)|) atTop (𝓝 0) := by
        simpa using htN.abs
      filter_upwards [hNt.eventually (gt_mem_nhds hδ₀),
        htN'.eventually (gt_mem_nhds (mul_pos hδ hδ₀))] with j hj1 hj2 n hn
      obtain ⟨hnW, hδn⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn1, hnN⟩ := hwin j n hnW
      have hNpos : (0 : ℝ) < d.N (σ j) := by exact_mod_cast (show 0 < d.N (σ j) by omega)
      refine hU' _ _ ?_ ?_ ?_ ?_
      · exact sample_eq_of_hpt hpt _ _
      · show |(n : ℝ) / d.N (σ j) - ((n + 1 : ℕ) : ℝ) / d.N (σ j)| < δ₀
        rw [show (n : ℝ) / d.N (σ j) - ((n + 1 : ℕ) : ℝ) / d.N (σ j) = -(1 / d.N (σ j)) by
          push_cast; ring, abs_neg, abs_of_pos (by positivity)]
        exact hj1
      · show (fun q => rootQ (q + 1) ^ n * rootQ (q + 1)) = fun q => rootQ (q + 1) ^ (n + 1)
        funext q
        rw [pow_succ]
      · refine (norm_phase_succ_sub_le (t j) hn1).trans_lt ?_
        have hδN : 0 < δ * d.N (σ j) := mul_pos hδ hNpos
        calc |t j| / n ≤ |t j| / (δ * d.N (σ j)) :=
              div_le_div_of_nonneg_left (abs_nonneg _) hδN hδn
          _ = |t j / d.N (σ j)| / δ := by
              rw [abs_div, abs_of_pos hNpos]; field_simp
          _ < δ₀ := by
              rw [div_lt_iff₀ hδ]; linarith
    have hNl : ∀ᶠ j in atTop, 8 * (M + 1) / (c * ε) ≤ (d.N (σ j) : ℝ) :=
      (tendsto_natCast_atTop_atTop.comp hNσ).eventually_ge_atTop _
    filter_upwards [hwf, hclose, hNl] with j hwj hcl hNj
    obtain ⟨hcard, hNpos, hle⟩ := hwj
    have hNpos' : (0 : ℝ) < d.N (σ j) := by exact_mod_cast hNpos
    set X : ℝ := ((d.window (σ j)).card : ℝ) with hX
    have hXpos : 0 < X := lt_of_lt_of_le (mul_pos hc hNpos') hcard
    -- the decomposition
    have e1 : avg f' j - avg f j = ((d.window (σ j)).card : ℂ)⁻¹ *
        ((∑ n ∈ d.window (σ j), (f (hrzStep P D (hrzSample d σ t j n)) -
          f (hrzSample d σ t j (n + 1)))) + (f (hrzSample d σ t j (d.hi (σ j) + 1)) -
            f (hrzSample d σ t j (d.lo (σ j))))) := by
      rw [havg, havg, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      rw [show d.window (σ j) = Finset.Icc (d.lo (σ j)) (d.hi (σ j)) from rfl,
        ← sum_Icc_sub_telescope (fun n => f (hrzSample d σ t j n)) hle,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [hf', BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk]
      ring
    have hfb : ∀ z, ‖f z‖ ≤ M := fun z => f.norm_coe_le_norm z
    have hD : ∀ n, ‖f (hrzStep P D (hrzSample d σ t j n)) - f (hrzSample d σ t j (n + 1))‖ ≤
        2 * M := by
      intro n
      have a1 := hfb (hrzStep P D (hrzSample d σ t j n))
      have a2 := hfb (hrzSample d σ t j (n + 1))
      exact (norm_sub_le _ _).trans (by linarith)
    have hT : ‖f (hrzSample d σ t j (d.hi (σ j) + 1)) - f (hrzSample d σ t j (d.lo (σ j)))‖ ≤
        2 * M := by
      have a1 := hfb (hrzSample d σ t j (d.hi (σ j) + 1))
      have a2 := hfb (hrzSample d σ t j (d.lo (σ j)))
      exact (norm_sub_le _ _).trans (by linarith)
    have hsplit := Finset.sum_filter_add_sum_filter_not (d.window (σ j))
      (fun n : ℕ => δ * d.N (σ j) ≤ n)
      (fun n => f (hrzStep P D (hrzSample d σ t j n)) - f (hrzSample d σ t j (n + 1)))
    have hA : ‖∑ n ∈ d.window (σ j), (f (hrzStep P D (hrzSample d σ t j n)) -
        f (hrzSample d σ t j (n + 1)))‖ ≤ X * (ε / 4) + 2 * M * (δ * d.N (σ j)) := by
      rw [← hsplit]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (norm_sum_le_card_mul hcl).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [hX]
        exact_mod_cast Finset.card_filter_le (d.window (σ j)) (fun n : ℕ => δ * d.N (σ j) ≤ n)
      · refine (norm_sum_le_card_mul fun n _ => hD n).trans ?_
        rw [mul_comm (2 * M)]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact card_filter_lt_le _ (fun n hn => (hwin j n hn).1) (by positivity)
    rw [e1, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hXpos]
    have hB1 : 2 * M * (δ * d.N (σ j)) ≤ ε * c * d.N (σ j) / 4 := by
      have : 2 * M * δ ≤ ε * c / 4 := by nlinarith
      nlinarith
    have hB2 : 2 * M ≤ ε * c * d.N (σ j) / 4 := by
      rw [div_le_iff₀ (mul_pos hc hε)] at hNj
      nlinarith
    have hB3 : ε * (c * d.N (σ j)) ≤ ε * X := mul_le_mul_of_nonneg_left hcard hε.le
    calc _ ≤ ‖∑ n ∈ d.window (σ j), (f (hrzStep P D (hrzSample d σ t j n)) -
          f (hrzSample d σ t j (n + 1)))‖ + ‖f (hrzSample d σ t j (d.hi (σ j) + 1)) -
            f (hrzSample d σ t j (d.lo (σ j)))‖ := norm_add_le _ _
      _ ≤ X * (ε / 4) + 2 * M * (δ * d.N (σ j)) + 2 * M := add_le_add hA hT
      _ ≤ X * ε := by nlinarith
  have hdiff : Tendsto (fun j => avg f' j - avg f j) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [key (ε / 2) (by positivity)] with j hj
    rw [dist_zero_right]
    linarith
  have e := tendsto_nhds_unique (h1.sub h2) hdiff
  exact sub_eq_zero.mp e

end

end GelfondSarnak.Morphic
