import GelfondSarnak.Morphic.TileAverages

/-!
# Proof of d:tile-frequencies

Paper, d:tile-frequencies: for an ergodic probability `μ` on the decorated orbit closure, a
growing letter `a` of positive slot mass whose strict predecessors carry no mass has tile
frequencies: the frequency of every word in the tile `U_m(a)` tends to its `μ`-probability.

The proof follows the paper without Perron–Frobenius theory and without the pointwise ergodic
theorem:
* `a` recurs (`active_self_of_mass`): a typical slot of `a` sits in a complete `d₀`-tile, and a
  non-recurrent `a` would force a slot of a strict predecessor into it;
* active slots carry positive mass, so active letters have a positive density in the active
  tiles (`activeCount_growth`), the passive part is negligible (`tendsto_passive_ratio`) and the
  active tile means contract (`tendsto_activeOsc`);
* the covering bounds averaged over `μ` (`measure_window_le`, `measure_window_ge`) pin the
  probability between the extreme active means, up to errors that vanish.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace GelfondSarnak.Morphic

noncomputable section

namespace MorphicPresentation

variable (D : MorphicPresentation)

theorem eq_of_mem_out (hS : D.SlotOutputs) {c c' : D.Letter} {v : ℂ} (hv : v ∈ D.out c)
    (hv' : v ∈ D.out c') : c = c' := by
  obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp hv
  obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hv'
  exact (hS c c' i j hi hj (hie.trans hje.symm)).1

@[simp] theorem tile_zero (c : D.Letter) : D.tile 0 c = D.out c := by
  simp [tile, letterIter]

/-- Paper, proof of d:dominant-component ("the same argument excludes a transient
component"): a letter of positive slot mass whose strict predecessors carry no mass lies in a
recurrent component. -/
theorem active_self_of_mass (hD : D.Decorated) (μ : Measure D.OrbitClosure)
    (hT : MeasurePreserving D.orbitShift μ μ) {a₀ : D.Letter}
    (hG : ∀ᵐ x ∂μ, ∀ i, x.1 i ∉ D.predSyms a₀) (hmass : 0 < D.letterMass μ a₀) :
    D.Active a₀ a₀ := by
  set B := D.coverBound 0 with hB
  have hE : μ {x : D.OrbitClosure | x.1 B ∈ D.out a₀} ≠ 0 := by
    have hS : MeasurableSet {x : D.OrbitClosure | x.1 0 ∈ D.out a₀} :=
      D.measurable_coord 0 (D.out a₀).toFinset.finite_toSet.measurableSet |>.congr
        (by ext x; simp)
    have : {x : D.OrbitClosure | x.1 B ∈ D.out a₀} =
        D.orbitShift^[B] ⁻¹' {x : D.OrbitClosure | x.1 0 ∈ D.out a₀} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, D.iterate_val, zero_add]
    rw [this, (hT.iterate B).measure_preimage hS.nullMeasurableSet]
    exact hmass.ne'
  obtain ⟨x, hxB, hx⟩ : ∃ x : D.OrbitClosure, x.1 B ∈ D.out a₀ ∧ ∀ i, x.1 i ∉ D.predSyms a₀ := by
    by_contra hno
    push Not at hno
    apply hE
    refine measure_mono_null (fun x hx => ?_) (ae_iff.mp hG)
    show ¬ ∀ i, x.1 i ∉ D.predSyms a₀
    obtain ⟨i, hi⟩ := hno x hx
    exact fun h => h i hi
  obtain ⟨suf, M, pre, hdec, hsuf, hpre, -, hM2⟩ :=
    D.covering_decomp hD a₀ x.1 x.2 hx 0 (2 * B + 1)
  have hlen : suf.length + (M.flatMap (D.tile 0)).length + pre.length = 2 * B + 1 := by
    have := congrArg List.length hdec
    simp only [seg_length, List.length_append] at this
    omega
  have hv : x.1 B ∈ M.flatMap (D.tile 0) := by
    have h1 : (seg x.1 (2 * B + 1)).getD B 0 = x.1 B := seg_getD (by omega)
    rw [hdec, List.getD_append _ _ _ _ (by simp only [List.length_append]; omega),
      List.getD_append_right _ _ _ _ (by omega)] at h1
    rw [← h1, List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  obtain ⟨c, hcM, hvc⟩ := List.mem_flatMap.mp hv
  rw [tile_zero] at hvc
  have hca : c = a₀ := D.eq_of_mem_out hD.2.2 hvc hxB
  subst hca
  obtain ⟨e, hce, hno⟩ := hM2 c hcM
  rw [zero_add] at hno
  have h := D.self_reaches_of_tile hD c hce hno
  exact ⟨h, h⟩

/-- A bound for the output lengths. -/
def outBound : ℕ := ∑ d, (D.out d).length

theorem length_out_le (d : D.Letter) : (D.out d).length ≤ D.outBound :=
  Finset.single_le_sum (f := fun d => (D.out d).length) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ d)

open Classical in
/-- Active slots in a tile come from active letters. -/
theorem windowCount_activeSlot_le (hS : D.SlotOutputs) (a₀ : D.Letter) (L : List D.Letter) :
    windowCount 1 (fun v => v 0 ∈ D.activeSyms a₀) (L.flatMap D.out) ≤
      L.countP (fun c => decide (D.Active a₀ c)) * D.outBound := by
  induction L with
  | nil =>
    have := windowCount_le 1 (fun v => v 0 ∈ D.activeSyms a₀) []
    simp only [List.flatMap_nil, List.length_nil] at this ⊢
    omega
  | cons d L ih =>
    rw [List.flatMap_cons]
    refine (windowCount_one_append_le _ _ _).trans ?_
    by_cases hd : D.Active a₀ d
    · have h1 := windowCount_le_length 1 le_rfl (fun v => v 0 ∈ D.activeSyms a₀) (D.out d)
      have h2 := D.length_out_le d
      simp only [List.countP_cons, hd, decide_true, ite_true]
      nlinarith
    · have h0 : windowCount 1 (fun v => v 0 ∈ D.activeSyms a₀) (D.out d) = 0 := by
        apply windowCount_eq_zero
        intro j hj hmem
        have hj' : j < (D.out d).length := by omega
        have hv : (D.out d).getD j 0 ∈ D.out d := by
          rw [List.getD_eq_getElem _ _ hj']
          exact List.getElem_mem _
        obtain ⟨c, hc, hvc⟩ := (D.mem_activeSyms).mp (show (D.out d).getD (j + 0) 0 ∈ _ from hmem)
        rw [add_zero] at hvc
        exact hd (D.eq_of_mem_out hS hv hvc ▸ hc)
      simp only [List.countP_cons, hd, decide_false, Bool.false_eq_true, ite_false, add_zero]
      omega

open Classical in
/-- Paper, proof of d:tile-frequencies: active slots carry positive mass, so the active
letters have positive density in the active tiles. -/
theorem activeCount_growth (hD : D.Decorated) (μ : Measure D.OrbitClosure)
    [IsProbabilityMeasure μ] (herg : Ergodic D.orbitShift μ) {a₀ : D.Letter}
    (ha₀ : D.Active a₀ a₀) (hG : ∀ᵐ x ∂μ, ∀ i, x.1 i ∉ D.predSyms a₀)
    (hmass : 0 < D.letterMass μ a₀)
    (hL : Tendsto (fun m => ((D.tile m a₀).length : ℝ)) atTop atTop) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ᶠ j in atTop,
      c₁ * (D.tile j a₀).length ≤ D.activeCount a₀ j a₀ := by
  have hT := herg.toMeasurePreserving
  have hne := hD.1
  set Q₁ : (Fin 1 → ℂ) → Prop := fun v => v 0 ∈ D.activeSyms a₀ with hQ₁
  set ρ := μ.real {x : D.OrbitClosure | x.1 0 ∈ D.out a₀} with hρ
  have hρpos : 0 < ρ := by
    rw [hρ, measureReal_def]
    exact ENNReal.toReal_pos hmass.ne' (measure_ne_top μ _)
  have hρE : ρ ≤ μ.real (D.windowEvent 1 Q₁) := by
    refine measureReal_mono (fun x hx => ?_) (measure_ne_top μ _)
    exact (D.mem_activeSyms).mpr ⟨a₀, ha₀, hx⟩
  have hG0 : (0 : ℝ) < D.growthBound := by exact_mod_cast D.growthBound_pos hne
  have hs0 : (0 : ℝ) < D.outBound := by
    have := List.length_pos_of_ne_nil (hne.2 a₀)
    exact_mod_cast lt_of_lt_of_le this (D.length_out_le a₀)
  obtain ⟨l, hl⟩ := ((D.tendsto_measure_noActive μ herg ha₀ hmass).eventually
    (gt_mem_nhds (show (0 : ℝ) < ρ / 3 by positivity))).exists
  have hbig := hL.eventually_gt_atTop (3 * (1 + 2 * l) * D.growthBound / ρ)
  refine ⟨ρ / (3 * D.outBound * D.growthBound ^ 2), by positivity, ?_⟩
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hbig
  refine eventually_atTop.mpr ⟨M₀ + 1, fun j hj => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have hm := hM₀ m (by omega)
  have hLpos : ∀ c, (0 : ℝ) < (D.tile m c).length := fun c => by
    exact_mod_cast List.length_pos_of_ne_nil (D.tile_ne_nil hne m c)
  set Lmin := ((D.tile m a₀).length : ℝ) / D.growthBound with hLmin
  have hLmin0 : 0 < Lmin := div_pos (hLpos a₀) hG0
  have hLc : ∀ c, D.Active a₀ c → Lmin ≤ (D.tile m c).length := by
    intro c hc
    rw [hLmin, div_le_iff₀ hG0]
    have : ((D.tile m a₀).length : ℝ) ≤ D.growthBound * (D.tile m c).length := by
      exact_mod_cast D.active_tile_length_le hD ha₀ hc m
    linarith
  have hw := D.measure_window_le hD μ hT ha₀ hG 1 le_rfl Q₁ m l Lmin hLmin0 hLc
  have herr : ((1 : ℕ) + 2 * (l : ℝ)) / Lmin < ρ / 3 := by
    rw [hLmin, div_div_eq_mul_div, div_lt_iff₀ (hLpos a₀)]
    rw [div_lt_iff₀ hρpos] at hm
    push_cast
    nlinarith
  push_cast at herr hw
  have hmax : ρ / 3 < D.meanMax a₀ ha₀ 1 Q₁ m := by linarith
  obtain ⟨c, hc, hcq⟩ := (D.activeSet a₀).exists_mem_eq_sup'
    ⟨a₀, D.mem_activeSet.mpr ha₀⟩ (D.tileMean 1 Q₁ m)
  have hcA := D.mem_activeSet.mp hc
  rw [meanMax, hcq, tileMean, lt_div_iff₀ (hLpos c)] at hmax
  have hslot : (windowCount 1 Q₁ (D.tile m c) : ℝ) ≤ D.activeCount a₀ m c * D.outBound := by
    exact_mod_cast D.windowCount_activeSlot_le hD.2.2 a₀ (D.letterIter m c)
  have hcount : (D.activeCount a₀ m c : ℝ) ≤ D.activeCount a₀ (m + 1) a₀ := by
    rw [D.activeCount_succ a₀ m a₀]
    exact_mod_cast List.le_sum_of_mem (List.mem_map_of_mem
      (D.active_mem_subst hD.2.1 hcA ha₀))
  have hcmp1 : ((D.tile m a₀).length : ℝ) ≤ D.growthBound * (D.tile m c).length := by
    exact_mod_cast D.active_tile_length_le hD ha₀ hcA m
  have hcmp2 : ((D.tile (m + 1) a₀).length : ℝ) ≤ D.growthBound * (D.tile m a₀).length := by
    exact_mod_cast D.tile_length_succ_le hne m a₀
  have hcmp : ((D.tile (m + 1) a₀).length : ℝ) ≤ D.growthBound ^ 2 * (D.tile m c).length := by
    nlinarith
  -- assemble
  have h1 : ρ / 3 * (D.tile m c).length ≤ D.outBound * D.activeCount a₀ (m + 1) a₀ := by
    nlinarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h2 : ρ * ((D.tile (m + 1) a₀).length : ℝ) ≤ ρ * (D.growthBound ^ 2 * (D.tile m c).length) :=
    mul_le_mul_of_nonneg_left hcmp hρpos.le
  nlinarith

/-- The number of occurrences of a word as a window count. -/
theorem wordCount_eq_windowCount {k : ℕ} (w : Fin k → ℂ) (U : List ℂ) :
    MorphicPresentation.wordCount w U = windowCount k (fun v => ∀ i, v i = w i) U := by
  classical
  unfold MorphicPresentation.wordCount windowCount window
  apply congrArg Finset.card
  ext j
  simp only [Finset.mem_filter]

theorem cyl_eq_windowEvent {k : ℕ} (w : Fin k → ℂ) :
    D.cyl k w = D.windowEvent k (fun v => ∀ i, v i = w i) := rfl

end MorphicPresentation

open MorphicPresentation in
/-- Paper, d:tile-frequencies: for an ergodic probability on the decorated orbit
closure, a growing letter of positive slot mass whose strict predecessors carry no mass has
tile frequencies equal to the cylinder probabilities. -/
theorem tileFrequencies_of : TileFrequencies := by
  intro D hD μ _ herg a₀ ha₀g hmass hpred k w
  have hT := herg.toMeasurePreserving
  have hne := hD.1
  have hG := D.ae_noPred μ hT a₀ hpred
  have ha₀ := D.active_self_of_mass hD μ hT hG hmass
  have hself : a₀ ∈ D.subst a₀ := (D.reaches_iff_mem_subst hD.2.1).mp ha₀.1
  have hmono : Monotone fun m => (D.tile m a₀).length :=
    monotone_nat_of_le_succ fun m => D.tile_length_le_of_mem_subst hself m
  have htop : Tendsto (fun m => (D.tile m a₀).length) atTop atTop := by
    refine tendsto_atTop_atTop_of_monotone hmono fun b => ?_
    obtain ⟨_, ⟨m, rfl⟩, hm⟩ := not_bddAbove_iff.mp ha₀g b
    exact ⟨m, hm.le⟩
  have hL : Tendsto (fun m => ((D.tile m a₀).length : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp htop
  have hLpos : ∀ m c, (0 : ℝ) < (D.tile m c).length := fun m c => by
    exact_mod_cast List.length_pos_of_ne_nil (D.tile_ne_nil hne m c)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- the empty word
    have hcyl : D.cyl 0 w = Set.univ := by ext x; simp [cyl]
    have hcount : ∀ U : List ℂ, MorphicPresentation.wordCount w U = U.length + 1 := by
      intro U
      simp [MorphicPresentation.wordCount]
    rw [hcyl, probReal_univ]
    have h1 : Tendsto (fun m => (1 : ℝ) / (D.tile m a₀).length) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hL
    have : Tendsto (fun m => 1 + 1 / ((D.tile m a₀).length : ℝ)) atTop (𝓝 1) := by
      have := h1.const_add 1
      rwa [add_zero] at this
    refine this.congr fun m => ?_
    rw [hcount]
    have := hLpos m a₀
    push_cast
    field_simp
  · set Q : (Fin k → ℂ) → Prop := fun v => ∀ i, v i = w i with hQ
    have hα := D.activeCount_growth hD μ herg ha₀ hG hmass hL
    have hpass := D.tendsto_passive_ratio hD ha₀ hα
    have hosc := D.tendsto_activeOsc ⟨hD.1, hD.2.1⟩ ha₀ k hk Q hL hpass
    have hA := D.tendsto_measure_noActive μ herg ha₀ hmass
    have hG0 : (0 : ℝ) < D.growthBound := by exact_mod_cast D.growthBound_pos hne
    have heq : ∀ m, (MorphicPresentation.wordCount w (D.tile m a₀) : ℝ) /
        (D.tile m a₀).length = D.tileMean k Q m a₀ := by
      intro m
      rw [tileMean, wordCount_eq_windowCount]
    simp_rw [heq, D.cyl_eq_windowEvent]
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨l, hl⟩ := (hA.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 3 by positivity))).exists
    have h1 := (Metric.tendsto_atTop.mp hosc) (ε / 3) (by positivity)
    obtain ⟨M₁, hM₁⟩ := h1
    obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp
      (hL.eventually_gt_atTop (3 * (k + 2 * l) * D.growthBound / ε))
    refine ⟨max M₁ M₂, fun m hm => ?_⟩
    have hosc_m := hM₁ m (le_of_max_le_left hm)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (D.activeOsc_nonneg ha₀ k Q m)] at hosc_m
    have hbig := hM₂ m (le_of_max_le_right hm)
    set Lmin := ((D.tile m a₀).length : ℝ) / D.growthBound with hLmin
    have hLmin0 : 0 < Lmin := div_pos (hLpos m a₀) hG0
    have hLc : ∀ c, D.Active a₀ c → Lmin ≤ (D.tile m c).length := by
      intro c hc
      rw [hLmin, div_le_iff₀ hG0]
      have : ((D.tile m a₀).length : ℝ) ≤ D.growthBound * (D.tile m c).length := by
        exact_mod_cast D.active_tile_length_le hD ha₀ hc m
      linarith
    have hup := D.measure_window_le hD μ hT ha₀ hG k hk Q m l Lmin hLmin0 hLc
    have hlow := D.measure_window_ge hD μ hT ha₀ hG k hk Q m l Lmin hLmin0 hLc
    have herr : ((k : ℝ) + 2 * l) / Lmin < ε / 3 := by
      rw [hLmin, div_div_eq_mul_div, div_lt_iff₀ (hLpos m a₀)]
      rw [div_lt_iff₀ hε] at hbig
      nlinarith
    have herr' : 2 * (l : ℝ) / Lmin ≤ ((k : ℝ) + 2 * l) / Lmin := by
      apply div_le_div_of_nonneg_right _ hLmin0.le
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      linarith
    have hmax := D.tileMean_le_meanMax ha₀ k Q m ha₀
    have hmin := D.meanMin_le_tileMean ha₀ k Q m ha₀
    have hA0 : 0 ≤ μ.real (D.noActive a₀ l) := measureReal_nonneg
    rw [activeOsc] at hosc_m
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

end

end GelfondSarnak.Morphic
