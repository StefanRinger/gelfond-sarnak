import GelfondSarnak.Morphic.PositiveTile

/-!
# Perron limits of the tile lengths

Paper, subsection before Proposition d:tile-frequencies: "Fix now a component … Call its
letters active and its strict descendants passive. Then `M = (C E; 0 B)`, `Λ^{-m}L_m → r`,
`Mr = Λr`, where `r_a > 0` exactly on active letters."

Proved here without further Perron–Frobenius theory: the ratios `q_m(a) = L_m(a)/(Λ^m r_a)` on
active letters satisfy `q_{m+1} = W q_m + e_m` with a row-stochastic positive matrix `W` (the
active block is positive by d:erasure) and nonnegative errors `e_m → 0` from the passive
letters (d:dominant-component in growth form, `dominantDescendantGrowth_of`). Hence the
minimum of `q_m` is nondecreasing and bounded (d:tile-growth), the oscillation contracts, and
all `q_m(a)` converge to one positive number.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace GelfondSarnak.Morphic

noncomputable section

/-- A nonnegative sequence with `x_{m+1} ≤ (1 − δ) x_m + ε_m`, `ε_m → 0`, tends to zero. -/
theorem tendsto_zero_of_contract {x ε : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hx0 : ∀ m, 0 ≤ x m) (hrec : ∀ m, x (m + 1) ≤ (1 - δ) * x m + ε m)
    (hε : Tendsto ε atTop (𝓝 0)) : Tendsto x atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hε) (δ * (η / 3)) (by positivity)
  have hstep : ∀ k, x (N + k) ≤ η / 3 + (1 - δ) ^ k * x N := by
    intro k
    induction k with
    | zero => simp; positivity
    | succ k ih =>
      have h1 := hrec (N + k)
      have h2 : ε (N + k) ≤ δ * (η / 3) := by
        have := hN (N + k) (Nat.le_add_right _ _)
        rw [Real.dist_eq, sub_zero] at this
        exact (le_abs_self _).trans this.le
      have h3 : (0 : ℝ) ≤ 1 - δ := by linarith
      rw [show N + (k + 1) = N + k + 1 by ring]
      calc x (N + k + 1) ≤ (1 - δ) * x (N + k) + ε (N + k) := h1
        _ ≤ (1 - δ) * (η / 3 + (1 - δ) ^ k * x N) + δ * (η / 3) := by
            gcongr
        _ = η / 3 + (1 - δ) ^ (k + 1) * x N := by ring
  have hpow : Tendsto (fun k : ℕ => (1 - δ) ^ k * x N) atTop (𝓝 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : (0 : ℝ) ≤ 1 - δ)
      (by linarith : 1 - δ < 1)
    simpa using this.mul_const (x N)
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hpow) (η / 3) (by positivity)
  refine ⟨N + K, fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have h1 := hstep (K + k)
  have h2 := hK (K + k) (Nat.le_add_right _ _)
  rw [Real.dist_eq, sub_zero] at h2
  have h3 : (1 - δ) ^ (K + k) * x N ≤ η / 3 := (le_abs_self _).trans h2.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hx0 _)]
  rw [← add_assoc] at h1
  linarith

open MorphicPresentation in
/-- Paper, before Proposition d:tile-frequencies: `Λ^{-m}L_m → r` on the active letters, for a
suitable normalization of the Perron vector `r` of the active block (here: `κ₀ r` for the given
eigenvector `r`). -/
theorem tendsto_tileLen_div_pow (D : MorphicPresentation) (hD : D.Decorated)
    (ν : Measure D.OrbitClosure) [IsProbabilityMeasure ν] (hν : Ergodic D.orbitShift ν)
    (a₀ : D.Letter) (hgr : D.Growing a₀) (hmass : 0 < D.letterMass ν a₀)
    (hpred : ∀ c, D.StrictPred c a₀ → D.letterMass ν c = 0) (Λ : ℝ) (r : D.Letter → ℝ)
    (hΛ1 : 1 < Λ) (hr : ∀ c, D.Active a₀ c → 0 < r c) (hr0 : ∀ c, ¬ D.Active a₀ c → r c = 0)
    (heig : ∀ b, D.Active a₀ b → ∑ c, (D.incidence b c : ℝ) * r c = Λ * r b) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ a, D.Active a₀ a →
      Tendsto (fun m => ((D.tile m a).length : ℝ) / Λ ^ m) atTop (𝓝 (κ₀ * r a)) := by
  classical
  have hT := hν.toMeasurePreserving
  have hG := D.ae_noPred ν hT a₀ hpred
  have ha₀ := D.active_self_of_mass hD ν hT hG hmass
  have hocc := hD.2.1
  have hne' := hD.1
  have hΛ0 : 0 < Λ := by linarith
  set act := Finset.univ.filter (D.Active a₀) with hact
  have hmem : ∀ a, a ∈ act ↔ D.Active a₀ a := fun a => by simp [hact]
  have hne : act.Nonempty := ⟨a₀, (hmem a₀).mpr ha₀⟩
  set len : ℕ → D.Letter → ℝ := fun m a => ((D.tile m a).length : ℝ) with hlendef
  have hlen_pos : ∀ m a, 0 < len m a := fun m a => by
    simp only [hlendef]
    exact_mod_cast List.length_pos_of_ne_nil (D.tile_ne_nil hne' m a)
  have hlen : ∀ m a, len (m + 1) a = ∑ c, (D.incidence a c : ℝ) * len m c := by
    intro m a
    have h := congrFun (D.tileLen_succ m) a
    simp only [tileLen, Matrix.mulVec, dotProduct] at h
    have h' : (((D.tile (m + 1) a).length : ℤ) : ℝ) =
        ((∑ c, D.incidence a c * ((D.tile m c).length : ℤ) : ℤ) : ℝ) := by rw [h]
    push_cast at h'
    exact h'
  have hinc0 : ∀ a c, (0 : ℝ) ≤ (D.incidence a c : ℝ) := fun a c => by
    simp only [incidence]; push_cast; positivity
  have hinc1 : ∀ a c, D.Active a₀ a → D.Active a₀ c → (1 : ℝ) ≤ (D.incidence a c : ℝ) := by
    intro a c ha hc
    have hrc : D.Reaches a c := D.reaches_trans ha.2 hc.1
    have hm : c ∈ D.subst a := (D.reaches_iff_mem_subst hocc).mp hrc
    simp only [incidence]
    exact_mod_cast List.count_pos_iff.mpr hm
  -- ratios, weights, errors
  set q : ℕ → D.Letter → ℝ := fun m a => len m a / (Λ ^ m * r a) with hqdef
  set w : D.Letter → D.Letter → ℝ := fun a c => (D.incidence a c : ℝ) * r c / (Λ * r a)
    with hwdef
  set e : ℕ → D.Letter → ℝ := fun m a => ∑ c ∈ Finset.univ.filter (fun c => ¬ D.Active a₀ c),
    (D.incidence a c : ℝ) / (Λ * r a) * (len m c / Λ ^ m) with hedef
  have hrec : ∀ m a, a ∈ act → q (m + 1) a = ∑ c ∈ act, w a c * q m c + e m a := by
    intro m a ha
    have hra := hr a ((hmem a).mp ha)
    rw [hqdef]
    simp only
    rw [hlen, ← Finset.sum_filter_add_sum_filter_not Finset.univ (D.Active a₀), ← hact,
      add_div, Finset.sum_div]
    congr 1
    · refine Finset.sum_congr rfl fun c hc => ?_
      have hrc := hr c ((hmem c).mp hc)
      simp only [hwdef]
      field_simp
      ring
    · rw [hedef, Finset.sum_div]
      refine Finset.sum_congr rfl fun c _ => ?_
      field_simp
      ring
  have hw0 : ∀ a c, a ∈ act → 0 ≤ w a c := fun a c ha => by
    have := hr a ((hmem a).mp ha)
    simp only [hwdef]
    by_cases hc : D.Active a₀ c
    · exact div_nonneg (mul_nonneg (hinc0 a c) (hr c hc).le) (by positivity)
    · rw [hr0 c hc]; simp
  have hwsum : ∀ a, a ∈ act → ∑ c ∈ act, w a c = 1 := by
    intro a ha
    have hra := hr a ((hmem a).mp ha)
    have h1 : ∑ c ∈ act, (D.incidence a c : ℝ) * r c = Λ * r a := by
      rw [← heig a ((hmem a).mp ha), hact, Finset.sum_filter]
      refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs with hc
      · rfl
      · rw [hr0 c hc, mul_zero]
    simp only [hwdef]
    rw [← Finset.sum_div, h1]
    field_simp
  have he0 : ∀ m a, a ∈ act → 0 ≤ e m a := by
    intro m a ha
    have hra := hr a ((hmem a).mp ha)
    refine Finset.sum_nonneg fun c _ => ?_
    have := hinc0 a c
    have := hlen_pos m c
    positivity
  have he : ∀ a, a ∈ act → Tendsto (fun m => e m a) atTop (𝓝 0) := by
    intro a ha
    have hra := hr a ((hmem a).mp ha)
    rw [show (0 : ℝ) = ∑ c ∈ Finset.univ.filter (fun c => ¬ D.Active a₀ c),
      (D.incidence a c : ℝ) / (Λ * r a) * 0 by simp]
    refine tendsto_finsetSum _ fun c hc => ?_
    rw [Finset.mem_filter] at hc
    by_cases h0 : (D.incidence a c : ℝ) = 0
    · simp only [h0, zero_div, zero_mul]
      exact tendsto_const_nhds
    · refine Tendsto.const_mul _ ?_
      have hm : c ∈ D.subst a := by
        by_contra hm
        apply h0
        simp only [incidence]
        rw [List.count_eq_zero.mpr hm]
        simp
      have hrc : D.Reaches a₀ c := D.reaches_trans ((hmem a).mp ha).1 (D.reaches_of_mem_subst hm)
      have hnc : ¬ D.Reaches c a₀ := fun h => hc.2 ⟨hrc, h⟩
      have := dominantDescendantGrowth_of D hD ν inferInstance hν a₀ hgr hmass hpred Λ r hr hr0
        heig c hrc hnc
      simpa [tileLen] using this
  set Et : ℕ → ℝ := fun m => ∑ a ∈ act, e m a with hEt
  have hEt0 : Tendsto Et atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ a ∈ act, (0 : ℝ) by simp]
    exact tendsto_finsetSum _ fun a ha => he a ha
  have he_le : ∀ m a, a ∈ act → e m a ≤ Et m := fun m a ha =>
    Finset.single_le_sum (fun b hb => he0 m b hb) ha
  -- minimum, maximum, oscillation
  set mn : ℕ → ℝ := fun m => act.inf' hne (q m) with hmn
  set mx : ℕ → ℝ := fun m => act.sup' hne (q m) with hmx
  have hmn_le : ∀ m a, a ∈ act → mn m ≤ q m a := fun m a ha => Finset.inf'_le _ ha
  have hle_mx : ∀ m a, a ∈ act → q m a ≤ mx m := fun m a ha => Finset.le_sup' (q m) ha
  -- the weights are bounded below
  set rmin := act.inf' hne r with hrmin
  set rmax := act.sup' hne r with hrmax
  have hrmin0 : 0 < rmin := by
    obtain ⟨c, hc, hc'⟩ := Finset.exists_mem_eq_inf' hne r
    rw [← hrmin] at hc'
    rw [hc']; exact hr c ((hmem c).mp hc)
  have hrmax0 : 0 < rmax := lt_of_lt_of_le hrmin0
    ((Finset.inf'_le r ((hmem a₀).mpr ha₀)).trans (Finset.le_sup' r ((hmem a₀).mpr ha₀)))
  set δ := rmin / (Λ * rmax) with hδdef
  have hδ0 : 0 < δ := by positivity
  have hwδ : ∀ a c, a ∈ act → c ∈ act → δ ≤ w a c := by
    intro a c ha hc
    have hra := hr a ((hmem a).mp ha)
    have h1 := hinc1 a c ((hmem a).mp ha) ((hmem c).mp hc)
    have h2 : rmin ≤ r c := Finset.inf'_le _ hc
    have h3 : r a ≤ rmax := Finset.le_sup' r ha
    simp only [hwdef, hδdef]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hrc := hr c ((hmem c).mp hc)
    calc rmin * (Λ * r a) ≤ r c * (Λ * rmax) :=
          mul_le_mul h2 (mul_le_mul_of_nonneg_left h3 hΛ0.le) (by positivity) hrc.le
      _ ≤ (D.incidence a c : ℝ) * r c * (Λ * rmax) :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hrc.le h1) (by positivity)
  have hδ1 : δ ≤ 1 := by
    have h1 := hwδ a₀ a₀ ((hmem a₀).mpr ha₀) ((hmem a₀).mpr ha₀)
    have h2 : w a₀ a₀ ≤ ∑ c ∈ act, w a₀ c :=
      Finset.single_le_sum (fun c _ => hw0 a₀ c ((hmem a₀).mpr ha₀)) ((hmem a₀).mpr ha₀)
    rw [hwsum a₀ ((hmem a₀).mpr ha₀)] at h2
    linarith
  -- one step
  have hlow : ∀ m a, a ∈ act → mn m ≤ q (m + 1) a := by
    intro m a ha
    rw [hrec m a ha]
    have h1 : mn m = ∑ c ∈ act, w a c * mn m := by rw [← Finset.sum_mul, hwsum a ha, one_mul]
    have h2 : ∑ c ∈ act, w a c * mn m ≤ ∑ c ∈ act, w a c * q m c :=
      Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left (hmn_le m c hc) (hw0 a c ha)
    linarith [he0 m a ha]
  have hhigh : ∀ m a, a ∈ act → q (m + 1) a ≤ mx m - δ * (mx m - mn m) + Et m := by
    intro m a ha
    rw [hrec m a ha]
    obtain ⟨c₀, hc₀, hc₀'⟩ := Finset.exists_mem_eq_inf' hne (q m)
    replace hc₀' : mn m = q m c₀ := hc₀'
    have h1 : ∑ c ∈ act, w a c * q m c =
        mx m - ∑ c ∈ act, w a c * (mx m - q m c) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, hwsum a ha, one_mul]
      ring
    have h2 : w a c₀ * (mx m - q m c₀) ≤ ∑ c ∈ act, w a c * (mx m - q m c) :=
      Finset.single_le_sum (f := fun c => w a c * (mx m - q m c))
        (fun c hc => mul_nonneg (hw0 a c ha) (by linarith [hle_mx m c hc])) hc₀
    have h3 : δ * (mx m - mn m) ≤ w a c₀ * (mx m - q m c₀) := by
      rw [← hc₀']
      exact mul_le_mul_of_nonneg_right (hwδ a c₀ ha hc₀)
        (by linarith [hle_mx m c₀ hc₀, hmn_le m c₀ hc₀])
    linarith [he_le m a ha]
  have hmono : Monotone mn := by
    refine monotone_nat_of_le_succ fun m => ?_
    obtain ⟨c, hc, hc'⟩ := Finset.exists_mem_eq_inf' hne (q (m + 1))
    replace hc' : mn (m + 1) = q (m + 1) c := hc'
    rw [hc']
    exact hlow m c hc
  have hosc : ∀ m, mx (m + 1) - mn (m + 1) ≤ (1 - δ) * (mx m - mn m) + Et m := by
    intro m
    obtain ⟨c, hc, hc'⟩ := Finset.exists_mem_eq_sup' hne (q (m + 1))
    obtain ⟨c', hc'', hc'''⟩ := Finset.exists_mem_eq_inf' hne (q (m + 1))
    replace hc' : mx (m + 1) = q (m + 1) c := hc'
    replace hc''' : mn (m + 1) = q (m + 1) c' := hc'''
    have h1 := hhigh m c hc
    have h2 := hlow m c' hc''
    rw [hc', hc''']
    nlinarith
  have hosc0 : Tendsto (fun m => mx m - mn m) atTop (𝓝 0) :=
    tendsto_zero_of_contract hδ0 hδ1
      (fun m => by linarith [hmn_le m a₀ ((hmem a₀).mpr ha₀), hle_mx m a₀ ((hmem a₀).mpr ha₀)])
      hosc hEt0
  -- the minimum is bounded
  obtain ⟨cp, -, hcp, -, hup, -⟩ := exists_tile_upper D hD ν hν a₀ hgr hmass hpred Λ
    ⟨hΛ1, r, hr, hr0, heig⟩
  have hbdd : ∀ m, mn m ≤ cp / r a₀ := by
    intro m
    have hra := hr a₀ ha₀
    refine (hmn_le m a₀ ((hmem a₀).mpr ha₀)).trans ?_
    simp only [hqdef, hlendef]
    rw [div_le_div_iff₀ (by positivity) hra]
    have := hup m a₀ ha₀
    nlinarith [pow_pos hΛ0 m]
  have hconv : Tendsto mn atTop (𝓝 (⨆ m, mn m)) :=
    tendsto_atTop_ciSup hmono ⟨cp / r a₀, by rintro _ ⟨m, rfl⟩; exact hbdd m⟩
  set κ₀ := ⨆ m, mn m with hκ₀
  have hmn0 : 0 < mn 0 := by
    obtain ⟨c, hc, hc'⟩ := Finset.exists_mem_eq_inf' hne (q 0)
    replace hc' : mn 0 = q 0 c := hc'
    rw [hc']
    have := hr c ((hmem c).mp hc)
    have := hlen_pos 0 c
    simp only [hqdef]
    positivity
  have hκpos : 0 < κ₀ :=
    lt_of_lt_of_le hmn0 (le_ciSup ⟨cp / r a₀, by rintro _ ⟨m, rfl⟩; exact hbdd m⟩ 0)
  refine ⟨κ₀, hκpos, fun a ha => ?_⟩
  have haa := (hmem a).mpr ha
  have hra := hr a ha
  have hqa : Tendsto (fun m => q m a) atTop (𝓝 κ₀) := by
    have hup' : Tendsto (fun m => mn m + (mx m - mn m)) atTop (𝓝 (κ₀ + 0)) :=
      hconv.add hosc0
    rw [add_zero] at hup'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hconv hup'
      (fun m => hmn_le m a haa) (fun m => ?_)
    simp only
    linarith [hle_mx m a haa]
  have : (fun m => ((D.tile m a).length : ℝ) / Λ ^ m) = fun m => r a * q m a := by
    funext m
    simp only [hqdef, hlendef]
    field_simp
  rw [this, mul_comm κ₀]
  exact hqa.const_mul (r a)

end

end GelfondSarnak.Morphic
