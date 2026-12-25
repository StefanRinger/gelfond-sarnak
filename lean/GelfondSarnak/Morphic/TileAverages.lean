import GelfondSarnak.Morphic.TileCovering

/-!
# Averaging the covering bounds over an invariant measure

Paper, proof of d:tile-frequencies. The covering bounds of `TileCovering.lean` hold for
every point free of predecessor slots, hence `μ`-almost everywhere. The number of `Q`-windows
in the first `H` coordinates is a sum of `H + 1 − K` shifted indicators, so its integral is
`(H + 1 − K) μ(E_Q)` by invariance alone: no pointwise ergodic theorem is needed. Dividing by
`H` and letting `H → ∞` gives `meanMin − O(l / L_min) − μ(A_l) ≤ μ(E_Q) ≤ meanMax +
O(l / L_min) + μ(A_l)` (`measure_window_le`, `measure_window_ge`), where `A_l` is the event that
the window `[0, 2l]` carries no active slot. By ergodicity `μ(A_l) → 0`
(`tendsto_measure_noActive`).
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace GelfondSarnak.Morphic

noncomputable section

/-- A linear bound with a smaller slope forces the inequality of the slopes. -/
theorem le_of_linear_bound {a b c : ℝ} (K : ℕ)
    (h : ∀ H : ℕ, K ≤ H → ((H + 1 - K : ℕ) : ℝ) * a ≤ b * H + c) : a ≤ b := by
  by_contra hab
  push Not at hab
  have hpos : 0 < a - b := by linarith
  set R := |c| + (K + 1) * |a| with hR
  obtain ⟨H, hH⟩ := exists_nat_gt (R / (a - b) + K)
  have hR0 : 0 ≤ R := by positivity
  have hHK : K ≤ H := by
    have : (0 : ℝ) ≤ R / (a - b) := div_nonneg hR0 hpos.le
    have : (K : ℝ) < H := by linarith
    exact_mod_cast this.le
  have h1 := h H hHK
  have hcast : ((H + 1 - K : ℕ) : ℝ) = H + 1 - K := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast] at h1
  have hKa : ((K : ℝ) - 1) * a ≤ (K + 1) * |a| := by
    have h0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    nlinarith [abs_nonneg a, le_abs_self a, neg_abs_le a]
  have h2 : (H : ℝ) * (a - b) ≤ R := by
    have := le_abs_self c
    nlinarith
  have h3 : R < (H : ℝ) * (a - b) := by
    have : R / (a - b) < H := by
      have : (0 : ℝ) ≤ K := Nat.cast_nonneg _
      linarith
    rwa [div_lt_iff₀ hpos] at this
  linarith

theorem ge_of_linear_bound {a b c : ℝ} (K : ℕ)
    (h : ∀ H : ℕ, K ≤ H → b * H - c ≤ ((H + 1 - K : ℕ) : ℝ) * a) : b ≤ a := by
  have := le_of_linear_bound (a := -a) (b := -b) (c := c) K fun H hH => by
    have := h H hH
    nlinarith
  linarith

namespace MorphicPresentation

variable (D : MorphicPresentation)

/-- The event that the window `[0, K)` satisfies `Q`. -/
def windowEvent (K : ℕ) (Q : (Fin K → ℂ) → Prop) : Set D.OrbitClosure :=
  {x | Q fun i => x.1 i}

theorem measurableSet_windowEvent (K : ℕ) (Q : (Fin K → ℂ) → Prop) :
    MeasurableSet (D.windowEvent K Q) := by
  classical
  have : D.windowEvent K Q = ⋃ w ∈ (Fintype.piFinset fun _ : Fin K => D.outputAlphabet).filter Q,
      D.cyl K w := by
    ext x
    simp only [windowEvent, Set.mem_ofPred_eq, Set.mem_iUnion, cyl, exists_prop,
      Finset.mem_filter, Fintype.mem_piFinset]
    constructor
    · intro hx
      exact ⟨fun i : Fin K => x.1 i,
        ⟨fun i => D.mem_outputAlphabet_of_mem_orbitClosure x.2 i, hx⟩, fun i => rfl⟩
    · rintro ⟨w, ⟨-, hw⟩, hxw⟩
      have : (fun i : Fin K => x.1 i) = w := funext hxw
      rw [this]
      exact hw
  rw [this]
  exact Finset.measurableSet_biUnion _ fun w _ => D.measurableSet_cyl K w

theorem iterate_val (x : D.OrbitClosure) (j i : ℕ) : (D.orbitShift^[j] x).1 i = x.1 (i + j) := by
  rw [orbitShift_iterate_val, seqShift_iterate]

/-- The window count of the first `H` coordinates as a sum of shifted indicators. -/
theorem windowCount_seg_eq_sum (K : ℕ) (Q : (Fin K → ℂ) → Prop) (H : ℕ) (x : D.OrbitClosure) :
    (windowCount K Q (seg x.1 H) : ℝ) = ∑ j ∈ Finset.range (H + 1 - K),
      (D.orbitShift^[j] ⁻¹' D.windowEvent K Q).indicator (fun _ => (1 : ℝ)) x := by
  classical
  unfold windowCount
  rw [Finset.card_filter, Nat.cast_sum, seg_length]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [Set.indicator_apply, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  refine if_congr ?_ rfl rfl
  have hw : window K (seg x.1 H) j = fun i : Fin K => (D.orbitShift^[j] x).1 i := by
    funext i
    rw [window, seg_getD (by omega), D.iterate_val, add_comm]
  rw [hw]
  rfl

theorem integrable_windowCount_seg (μ : Measure D.OrbitClosure) [IsFiniteMeasure μ]
    (K : ℕ) (Q : (Fin K → ℂ) → Prop) (H : ℕ) :
    Integrable (fun x => (windowCount K Q (seg x.1 H) : ℝ)) μ := by
  have hmeas : ∀ j, MeasurableSet (D.orbitShift^[j] ⁻¹' D.windowEvent K Q) := fun j =>
    (D.continuous_orbitShift.iterate j).measurable (D.measurableSet_windowEvent K Q)
  simp_rw [D.windowCount_seg_eq_sum K Q H]
  exact integrable_finsetSum _ fun j _ => (integrable_const (1 : ℝ)).indicator (hmeas j)

/-- The integral of the window count is the number of windows times the measure of the
event, by invariance. -/
theorem integral_windowCount_seg (μ : Measure D.OrbitClosure) [IsFiniteMeasure μ]
    (hT : MeasurePreserving D.orbitShift μ μ) (K : ℕ) (Q : (Fin K → ℂ) → Prop) (H : ℕ) :
    ∫ x, (windowCount K Q (seg x.1 H) : ℝ) ∂μ =
      ((H + 1 - K : ℕ) : ℝ) * μ.real (D.windowEvent K Q) := by
  have hE := D.measurableSet_windowEvent K Q
  have hmeas : ∀ j, MeasurableSet (D.orbitShift^[j] ⁻¹' D.windowEvent K Q) := fun j =>
    (D.continuous_orbitShift.iterate j).measurable hE
  simp_rw [D.windowCount_seg_eq_sum K Q H]
  rw [integral_finsetSum _ fun j _ => (integrable_const (1 : ℝ)).indicator (hmeas j)]
  have : ∀ j ∈ Finset.range (H + 1 - K),
      ∫ x, (D.orbitShift^[j] ⁻¹' D.windowEvent K Q).indicator (fun _ => (1 : ℝ)) x ∂μ =
        μ.real (D.windowEvent K Q) := by
    intro j _
    rw [integral_indicator_const _ (hmeas j), smul_eq_mul, mul_one,
      (hT.iterate j).measureReal_preimage hE.nullMeasurableSet]
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Almost every point carries no slot of a strict predecessor. -/
theorem ae_noPred (μ : Measure D.OrbitClosure) (hT : MeasurePreserving D.orbitShift μ μ)
    (a₀ : D.Letter) (hpred : ∀ c, D.StrictPred c a₀ → D.letterMass μ c = 0) :
    ∀ᵐ x ∂μ, ∀ i, x.1 i ∉ D.predSyms a₀ := by
  classical
  rw [ae_all_iff]
  intro i
  rw [ae_iff]
  simp only [not_not]
  have hS : MeasurableSet {x : D.OrbitClosure | x.1 0 ∈ D.predSyms a₀} :=
    D.measurable_coord 0 (D.predSyms a₀).finite_toSet.measurableSet
  have h0 : μ {x : D.OrbitClosure | x.1 0 ∈ D.predSyms a₀} = 0 := by
    have hsub : {x : D.OrbitClosure | x.1 0 ∈ D.predSyms a₀} ⊆
        ⋃ c ∈ Finset.univ.filter (fun c => D.StrictPred c a₀),
          {x : D.OrbitClosure | x.1 0 ∈ D.out c} := by
      intro x hx
      obtain ⟨c, hc, hv⟩ := (D.mem_predSyms).mp hx
      simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
      exact ⟨c, hc, hv⟩
    refine measure_mono_null hsub ?_
    refine (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun c hc => ?_
    exact hpred c (Finset.mem_filter.mp hc).2
  have : {x : D.OrbitClosure | x.1 i ∈ D.predSyms a₀} =
      D.orbitShift^[i] ⁻¹' {x : D.OrbitClosure | x.1 0 ∈ D.predSyms a₀} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, D.iterate_val, zero_add]
  rw [this, (hT.iterate i).measure_preimage hS.nullMeasurableSet, h0]

/-- The event of a window `[0, 2l]` without active slots. -/
def noActive (a₀ : D.Letter) (l : ℕ) : Set D.OrbitClosure :=
  D.windowEvent (2 * l + 1) fun v => ∀ i, v i ∉ D.activeSyms a₀

open Classical in
/-- Paper, proof of d:tile-frequencies: the frequency of a window event is at most the
largest active `m`-tile mean, up to `O(l / L_min)` and the mass of `A_l`. -/
theorem measure_window_le (hD : D.Decorated) (μ : Measure D.OrbitClosure)
    [IsProbabilityMeasure μ] (hT : MeasurePreserving D.orbitShift μ μ) {a₀ : D.Letter}
    (ha₀ : D.Active a₀ a₀) (hG : ∀ᵐ x ∂μ, ∀ i, x.1 i ∉ D.predSyms a₀) (K : ℕ) (hK : 1 ≤ K)
    (Q : (Fin K → ℂ) → Prop) (m l : ℕ) (Lmin : ℝ) (hLmin : 0 < Lmin)
    (hLc : ∀ c, D.Active a₀ c → Lmin ≤ (D.tile m c).length) :
    μ.real (D.windowEvent K Q) ≤
      D.meanMax a₀ ha₀ K Q m + (K + 2 * l) / Lmin + μ.real (D.noActive a₀ l) := by
  set b := D.meanMax a₀ ha₀ K Q m + (K + 2 * l) / Lmin
  set B := D.coverBound m
  set c : ℝ := 2 * l + 2 * K + 2 * B
  set S := fun v : Fin (2 * l + 1) → ℂ => ∀ i, v i ∉ D.activeSyms a₀
  refine le_of_linear_bound (c := c) K fun H hH => ?_
  have hpt : ∀ᵐ x ∂μ, (windowCount K Q (seg x.1 H) : ℝ) ≤
      b * H + windowCount (2 * l + 1) S (seg x.1 H) + c := by
    filter_upwards [hG] with x hx
    obtain ⟨suf, M, pre, hdec, hsuf, hpre, hM, -⟩ :=
      D.covering_decomp hD a₀ x.1 x.2 hx m H
    have := D.covering_upper hD ha₀ K hK Q m l B Lmin hLmin hLc suf M pre hsuf hpre hM
    rw [← hdec, seg_length] at this
    exact this
  have hN := D.integrable_windowCount_seg μ (2 * l + 1) S H
  have hg1 : Integrable (fun x : D.OrbitClosure =>
      b * H + (windowCount (2 * l + 1) S (seg x.1 H) : ℝ)) μ := (integrable_const _).add hN
  have hg : Integrable (fun x : D.OrbitClosure =>
      b * H + (windowCount (2 * l + 1) S (seg x.1 H) : ℝ) + c) μ := hg1.add (integrable_const c)
  have hint := integral_mono_ae (D.integrable_windowCount_seg μ K Q H) hg hpt
  rw [D.integral_windowCount_seg μ hT, integral_add hg1 (integrable_const c),
    integral_add (integrable_const _) hN, D.integral_windowCount_seg μ hT] at hint
  simp only [integral_const, probReal_univ, one_smul] at hint
  have hA0 : 0 ≤ μ.real (D.windowEvent (2 * l + 1) S) := measureReal_nonneg
  have hcast : ((H + 1 - (2 * l + 1) : ℕ) : ℝ) ≤ H := by exact_mod_cast Nat.sub_le_of_le_add (by omega)
  have : ((H + 1 - (2 * l + 1) : ℕ) : ℝ) * μ.real (D.windowEvent (2 * l + 1) S) ≤
      H * μ.real (D.noActive a₀ l) := mul_le_mul_of_nonneg_right hcast hA0
  calc ((H + 1 - K : ℕ) : ℝ) * μ.real (D.windowEvent K Q)
      ≤ b * H + ((H + 1 - (2 * l + 1) : ℕ) : ℝ) * μ.real (D.windowEvent (2 * l + 1) S) + c := hint
    _ ≤ (b + μ.real (D.noActive a₀ l)) * H + c := by nlinarith

open Classical in
/-- Paper, proof of d:tile-frequencies: the frequency of a window event is at least the
smallest active `m`-tile mean, up to `O(l / L_min)` and the mass of `A_l`. -/
theorem measure_window_ge (hD : D.Decorated) (μ : Measure D.OrbitClosure)
    [IsProbabilityMeasure μ] (hT : MeasurePreserving D.orbitShift μ μ) {a₀ : D.Letter}
    (ha₀ : D.Active a₀ a₀) (hG : ∀ᵐ x ∂μ, ∀ i, x.1 i ∉ D.predSyms a₀) (K : ℕ) (hK : 1 ≤ K)
    (Q : (Fin K → ℂ) → Prop) (m l : ℕ) (Lmin : ℝ) (hLmin : 0 < Lmin)
    (hLc : ∀ c, D.Active a₀ c → Lmin ≤ (D.tile m c).length) :
    D.meanMin a₀ ha₀ K Q m - 2 * l / Lmin - μ.real (D.noActive a₀ l) ≤
      μ.real (D.windowEvent K Q) := by
  set b := D.meanMin a₀ ha₀ K Q m - 2 * l / Lmin
  set B := D.coverBound m
  set c : ℝ := 2 * l + 2 * B
  set S := fun v : Fin (2 * l + 1) → ℂ => ∀ i, v i ∉ D.activeSyms a₀
  refine ge_of_linear_bound (c := c) K fun H hH => ?_
  have hpt : ∀ᵐ x ∂μ, b * H - windowCount (2 * l + 1) S (seg x.1 H) - c ≤
      (windowCount K Q (seg x.1 H) : ℝ) := by
    filter_upwards [hG] with x hx
    obtain ⟨suf, M, pre, hdec, hsuf, hpre, hM, -⟩ :=
      D.covering_decomp hD a₀ x.1 x.2 hx m H
    have := D.covering_lower hD ha₀ K hK Q m l B Lmin hLmin hLc suf M pre hsuf hpre hM
    rw [← hdec, seg_length] at this
    exact this
  have hN := D.integrable_windowCount_seg μ (2 * l + 1) S H
  have hg1 : Integrable (fun x : D.OrbitClosure =>
      b * H - (windowCount (2 * l + 1) S (seg x.1 H) : ℝ)) μ := (integrable_const _).sub hN
  have hg : Integrable (fun x : D.OrbitClosure =>
      b * H - (windowCount (2 * l + 1) S (seg x.1 H) : ℝ) - c) μ := hg1.sub (integrable_const c)
  have hint := integral_mono_ae hg (D.integrable_windowCount_seg μ K Q H) hpt
  rw [D.integral_windowCount_seg μ hT, integral_sub hg1 (integrable_const c),
    integral_sub (integrable_const _) hN, D.integral_windowCount_seg μ hT] at hint
  simp only [integral_const, probReal_univ, one_smul] at hint
  have hA0 : 0 ≤ μ.real (D.windowEvent (2 * l + 1) S) := measureReal_nonneg
  have hcast : ((H + 1 - (2 * l + 1) : ℕ) : ℝ) ≤ H := by exact_mod_cast Nat.sub_le_of_le_add (by omega)
  have : ((H + 1 - (2 * l + 1) : ℕ) : ℝ) * μ.real (D.windowEvent (2 * l + 1) S) ≤
      H * μ.real (D.noActive a₀ l) := mul_le_mul_of_nonneg_right hcast hA0
  calc (b - μ.real (D.noActive a₀ l)) * H - c
      ≤ b * H - ((H + 1 - (2 * l + 1) : ℕ) : ℝ) * μ.real (D.windowEvent (2 * l + 1) S) - c := by
        nlinarith
    _ ≤ ((H + 1 - K : ℕ) : ℝ) * μ.real (D.windowEvent K Q) := hint

/-- Paper, proof of d:tile-frequencies: by ergodicity, long windows without active slots
have vanishing probability. -/
theorem tendsto_measure_noActive (μ : Measure D.OrbitClosure) [IsProbabilityMeasure μ]
    (herg : Ergodic D.orbitShift μ) {a₀ : D.Letter} (ha₀ : D.Active a₀ a₀)
    (hmass : 0 < D.letterMass μ a₀) :
    Tendsto (fun l => μ.real (D.noActive a₀ l)) atTop (𝓝 0) := by
  set Nv : Set D.OrbitClosure := {x | ∀ i, x.1 i ∉ D.activeSyms a₀} with hNv
  have hmeasA : ∀ l, MeasurableSet (D.noActive a₀ l) := fun l =>
    D.measurableSet_windowEvent _ _
  have hanti : Antitone (D.noActive a₀) := by
    intro l l' hll' x hx i
    have := hx ⟨i.1, by omega⟩
    exact this
  have hinter : ⋂ l, D.noActive a₀ l = Nv := by
    ext x
    simp only [Set.mem_iInter, noActive, windowEvent, Set.mem_ofPred_eq, hNv]
    constructor
    · intro h i
      exact h i ⟨i, by omega⟩
    · intro h l i
      exact h i
  have hNvm : MeasurableSet Nv := by
    rw [← hinter]
    exact MeasurableSet.iInter hmeasA
  -- `Nv` is invariant up to null sets, hence null or conull
  have hsub : Nv ⊆ D.orbitShift ⁻¹' Nv := by
    intro x hx i
    have := hx (i + 1)
    simpa [orbitShift, seqShift] using this
  have hae : Nv =ᵐ[μ] ∅ ∨ Nv =ᵐ[μ] Set.univ :=
    herg.ae_empty_or_univ_of_ae_le_preimage' hNvm.nullMeasurableSet
      (Filter.Eventually.of_forall hsub) (measure_ne_top μ _)
  have hNv0 : μ Nv = 0 := by
    rcases hae with h | h
    · rw [measure_congr h, measure_empty]
    · exfalso
      have h1 : μ Nvᶜ = 0 := by
        rw [← ae_eq_univ]
        exact h
      have h2 : {x : D.OrbitClosure | x.1 0 ∈ D.out a₀} ⊆ Nvᶜ := by
        intro x hx hxN
        exact hxN 0 ((D.mem_activeSyms).mpr ⟨a₀, ha₀, hx⟩)
      have := measure_mono_null h2 h1
      rw [letterMass] at hmass
      rw [this] at hmass
      exact lt_irrefl _ hmass
  have ht := tendsto_measure_iInter_atTop (μ := μ) (fun l => (hmeasA l).nullMeasurableSet) hanti
    ⟨0, measure_ne_top μ _⟩
  rw [hinter, hNv0] at ht
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  simpa [Function.comp_def, measureReal_def] using this

end MorphicPresentation

end

end GelfondSarnak.Morphic
