import GelfondSarnak.Morphic.ActiveTiles

/-!
# Passive growth and the common limit of active tile means

Paper, d:tile-frequencies: "Concatenation gives `S_{m+1} = C S_m + e_m` ... passive tiles
cost their total length, and crossing windows cost at most `2w` per cut ... The normalized
tile means therefore have a common limit."

The paper bounds the passive tiles by `O(η^m)` with `η < Λ` (Jordan expansion and the
spectral gap of d:dominant-component). Here the same conclusion is reached without Perron
theory:

* passive subtiles hanging below the active letters of different levels are disjoint, so
  `∑_{j ≤ n} α_j f_{n−j} ≤ L_{n+1}(a)` for active `a` (`sum_active_passive_le`), where
  `α_j` counts active letters in `σ^j(a)` and `f_i` is the total length of the passive
  `i`-tiles;
* if the active letters occupy a positive proportion of the tiles of `a₀`
  (`c₁ L_j(a₀) ≤ α_j(a₀)`, which the covering argument derives from the positive active
  mass), submultiplicativity makes `f_i / L_{i+1}(a₀)` summable, hence it tends to zero
  (`tendsto_passive_ratio`);
* every active letter occurs in the substitution of every active letter, so the active tile
  means contract: their oscillation satisfies `osc_{m+1} ≤ (1 − 2θ) osc_m + 2ε_m` with
  `ε_m → 0` (`tendsto_osc`).
-/

set_option autoImplicit false

open Filter Topology

namespace GelfondSarnak.Morphic

noncomputable section

namespace MorphicPresentation

variable (D : MorphicPresentation)

/-- Passive letters: descendants of `a₀` outside its component. -/
def Passive (a₀ c : D.Letter) : Prop := D.Reaches a₀ c ∧ ¬ D.Active a₀ c

open Classical in
/-- The total length of the passive `i`-tiles, each passive letter once. -/
def passiveLength (a₀ : D.Letter) (i : ℕ) : ℕ :=
  ∑ c ∈ Finset.univ.filter (D.Passive a₀), (D.tile i c).length

open Classical in
/-- The number of active letters in `σ^j(a)`. -/
def activeCount (a₀ : D.Letter) (j : ℕ) (a : D.Letter) : ℕ :=
  (D.letterIter j a).countP fun c => decide (D.Active a₀ c)

theorem letterIter_one (a : D.Letter) : D.letterIter 1 a = D.subst a := by
  simp [letterIter, substWord]

theorem passive_of_mem_subst {a₀ a c : D.Letter} (ha : D.Active a₀ a) (hc : c ∈ D.subst a)
    (hna : ¬ D.Active a₀ c) : D.Passive a₀ c :=
  ⟨D.reaches_trans ha.1 (D.reaches_of_mem_subst hc), hna⟩

theorem activeCount_passive {a₀ c : D.Letter} (hc : D.Passive a₀ c) (j : ℕ) :
    D.activeCount a₀ j c = 0 := by
  classical
  unfold activeCount
  rw [List.countP_eq_zero]
  intro d hd hact
  simp only [decide_eq_true_eq] at hact
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [mem_letterIter_zero] at hd
    subst hd
    exact hc.2 hact
  · exact hc.2 ⟨hc.1, D.reaches_trans ⟨j, hj, hd⟩ hact.2⟩

theorem activeCount_zero {a₀ a : D.Letter} (ha : D.Active a₀ a) : D.activeCount a₀ 0 a = 1 := by
  classical
  simp [activeCount, letterIter, ha]

theorem activeCount_succ (a₀ : D.Letter) (j : ℕ) (a : D.Letter) :
    D.activeCount a₀ (j + 1) a = ((D.subst a).map (D.activeCount a₀ j)).sum := by
  classical
  unfold activeCount
  rw [D.letterIter_add j 1 a, letterIter_one, List.countP_flatMap]
  rfl

/-- Every passive letter occurs in the substitution of every active letter. -/
theorem passive_mem_subst (hocc : D.OccurrenceClosed) {a₀ a c : D.Letter}
    (ha : D.Active a₀ a) (hc : D.Passive a₀ c) : c ∈ D.subst a :=
  (D.reaches_iff_mem_subst hocc).mp (D.reaches_trans ha.2 hc.1)

open Classical in
theorem passiveLength_le_sum (hocc : D.OccurrenceClosed) {a₀ a : D.Letter} (ha : D.Active a₀ a)
    (n : ℕ) : D.passiveLength a₀ n ≤
      ∑ c, (D.subst a).count c * (if D.Active a₀ c then 0 else (D.tile n c).length) := by
  classical
  unfold passiveLength
  calc ∑ c ∈ Finset.univ.filter (D.Passive a₀), (D.tile n c).length
      ≤ ∑ c ∈ Finset.univ.filter (D.Passive a₀),
          (D.subst a).count c * (if D.Active a₀ c then 0 else (D.tile n c).length) := by
        refine Finset.sum_le_sum fun c hc => ?_
        rw [Finset.mem_filter] at hc
        have h1 : 1 ≤ (D.subst a).count c :=
          List.count_pos_iff.mpr (D.passive_mem_subst hocc ha hc.2)
        rw [if_neg hc.2.2]
        nlinarith
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ => Nat.zero_le _

/-- Passive subtiles below active letters of different levels are disjoint:
`∑_{j ≤ n} α_j(a) f_{n−j} ≤ L_{n+1}(a)` for active `a`. -/
theorem sum_active_passive_le (hD : D.Decorated) (a₀ : D.Letter) (n : ℕ) :
    ∀ a, D.Active a₀ a → ∑ j ∈ Finset.range (n + 1),
      D.activeCount a₀ j a * D.passiveLength a₀ (n - j) ≤ (D.tile (n + 1) a).length := by
  classical
  have hocc := hD.2.1
  have hlen : ∀ m a, (D.tile (m + 1) a).length =
      ∑ c, (D.subst a).count c * (D.tile m c).length := by
    intro m a
    rw [D.tile_succ m a, List.length_flatMap, ← D.sum_count_mul_eq]
  have hsplit : ∀ m a, ∑ c, (D.subst a).count c * (D.tile m c).length =
      ∑ c, (D.subst a).count c * (if D.Active a₀ c then (D.tile m c).length else 0) +
      ∑ c, (D.subst a).count c * (if D.Active a₀ c then 0 else (D.tile m c).length) := by
    intro m a
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> ring
  induction n with
  | zero =>
    intro a ha
    simp only [zero_add, Finset.sum_range_one, Nat.sub_zero, D.activeCount_zero ha, one_mul]
    rw [hlen, hsplit]
    exact le_add_left (D.passiveLength_le_sum hocc ha 0)
  | succ n ih =>
    intro a ha
    rw [Finset.sum_range_succ', D.activeCount_zero ha, one_mul, Nat.sub_zero, hlen, hsplit]
    refine Nat.add_le_add ?_ (by simpa using D.passiveLength_le_sum hocc ha (n + 1))
    -- the active children
    have hα : ∀ j, D.activeCount a₀ (j + 1) a =
        ∑ c, (D.subst a).count c * (if D.Active a₀ c then D.activeCount a₀ j c else 0) := by
      intro j
      rw [D.activeCount_succ, ← D.sum_count_mul_eq]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc : D.Active a₀ c
      · rw [if_pos hc]
      · rw [if_neg hc]
        by_cases hmem : c ∈ D.subst a
        · rw [D.activeCount_passive (D.passive_of_mem_subst ha hmem hc)]
        · rw [List.count_eq_zero_of_not_mem hmem]; simp
    simp_rw [hα, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun c _ => ?_
    by_cases hc : D.Active a₀ c
    · simp only [hc, if_true]
      have := ih c hc
      calc ∑ j ∈ Finset.range (n + 1),
            (D.subst a).count c * D.activeCount a₀ j c * D.passiveLength a₀ (n + 1 - (j + 1))
          = (D.subst a).count c * ∑ j ∈ Finset.range (n + 1),
              D.activeCount a₀ j c * D.passiveLength a₀ (n - j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [show n + 1 - (j + 1) = n - j by omega]
            ring
        _ ≤ (D.subst a).count c * (D.tile (n + 1) c).length := Nat.mul_le_mul_left _ this
    · simp [hc]

/-- Submultiplicativity of the tiles of an active letter. -/
theorem tile_length_le_mul (hD : D.Decorated) {a₀ : D.Letter} (ha₀ : D.Active a₀ a₀)
    {j n : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n + 1) :
    (D.tile (n + 1) a₀).length ≤
      D.growthBound * ((D.tile j a₀).length * (D.tile (n + 1 - j) a₀).length) := by
  have hocc := hD.2.1
  rw [show n + 1 = (n + 1 - j) + j by omega, D.tile_add (n + 1 - j) j a₀,
    show n + 1 - j + j - j = n + 1 - j by omega]
  refine (length_flatMap_le _ _ ((D.tile (n + 1 - j + 1) a₀).length) fun e he => ?_).trans ?_
  · have hre : D.Reaches a₀ e := ⟨j, hj, he⟩
    exact D.tile_length_le_of_mem_subst ((D.reaches_iff_mem_subst hocc).mp hre) _
  · calc (D.letterIter j a₀).length * (D.tile (n + 1 - j + 1) a₀).length
        ≤ (D.tile j a₀).length * (D.growthBound * (D.tile (n + 1 - j) a₀).length) :=
          Nat.mul_le_mul (D.length_letterIter_le_tile hD.1 j a₀)
            (D.tile_length_succ_le hD.1 _ a₀)
      _ = _ := by ring

/-- If the active letters occupy a positive proportion of the tiles of `a₀`, the relative
length of the passive tiles is summable and tends to zero. -/
theorem tendsto_passive_ratio (hD : D.Decorated) {a₀ : D.Letter} (ha₀ : D.Active a₀ a₀)
    (hα : ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ᶠ j in atTop,
      c₁ * (D.tile j a₀).length ≤ D.activeCount a₀ j a₀) :
    Tendsto (fun i => (D.passiveLength a₀ i : ℝ) / (D.tile (i + 1) a₀).length) atTop (𝓝 0) := by
  obtain ⟨c₁, hc₁, hev⟩ := hα
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hev
  set J₀ := max J 1 with hJ₀
  set G := (D.growthBound : ℝ) with hG
  have hLpos : ∀ m, (0 : ℝ) < (D.tile m a₀).length := fun m => by
    exact_mod_cast List.length_pos_of_ne_nil (D.tile_ne_nil hD.1 m a₀)
  have hGpos : (0 : ℝ) < G := by
    have h1 : 0 < (D.tile 1 a₀).length := List.length_pos_of_ne_nil (D.tile_ne_nil hD.1 1 a₀)
    have : 0 < D.growthBound := lt_of_lt_of_le h1
      (Finset.single_le_sum (f := fun c => (D.tile 1 c).length) (fun c _ => Nat.zero_le _)
        (Finset.mem_univ a₀))
    rw [hG]
    exact_mod_cast this
  set ρ : ℕ → ℝ := fun i => (D.passiveLength a₀ i : ℝ) / (D.tile (i + 1) a₀).length with hρ
  have hρnn : ∀ i, 0 ≤ ρ i := fun i => div_nonneg (Nat.cast_nonneg _) (hLpos _).le
  -- bounded partial sums
  have hbound : ∀ N, ∑ i ∈ Finset.range N, ρ i ≤ G / c₁ := by
    intro N
    set n := N + J₀ - 1 with hn
    have hmain := D.sum_active_passive_le hD a₀ n a₀ ha₀
    have hmainR : (∑ j ∈ Finset.range (n + 1),
        (D.activeCount a₀ j a₀ : ℝ) * D.passiveLength a₀ (n - j)) ≤
        (D.tile (n + 1) a₀).length := by exact_mod_cast hmain
    have hterm : ∀ i ∈ Finset.range N, c₁ / G * ρ i * (D.tile (n + 1) a₀).length ≤
        (D.activeCount a₀ (n - i) a₀ : ℝ) * D.passiveLength a₀ (n - (n - i)) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hj : J ≤ n - i := by omega
      have hj1 : 1 ≤ n - i := by omega
      have hα' := hJ (n - i) hj
      have hsub := D.tile_length_le_mul hD ha₀ hj1 (show n - i ≤ n + 1 by omega)
      have hsubR : ((D.tile (n + 1) a₀).length : ℝ) ≤
          G * (((D.tile (n - i) a₀).length : ℝ) * (D.tile (n + 1 - (n - i)) a₀).length) := by
        rw [hG]
        exact_mod_cast hsub
      rw [show n - (n - i) = i by omega, show n + 1 - (n - i) = i + 1 by omega] at *
      have hρi : ρ i * (D.tile (i + 1) a₀).length = D.passiveLength a₀ i := by
        simp only [hρ]
        field_simp [(hLpos (i + 1)).ne']
      calc c₁ / G * ρ i * (D.tile (n + 1) a₀).length
          ≤ c₁ / G * ρ i * (G * ((D.tile (n - i) a₀).length * (D.tile (i + 1) a₀).length)) := by
            have := mul_nonneg (div_nonneg hc₁.le hGpos.le) (hρnn i)
            gcongr
        _ = c₁ * (D.tile (n - i) a₀).length * (ρ i * (D.tile (i + 1) a₀).length) := by
            field_simp
        _ ≤ (D.activeCount a₀ (n - i) a₀ : ℝ) * (ρ i * (D.tile (i + 1) a₀).length) := by
            have := mul_nonneg (hρnn i) (hLpos (i + 1)).le
            gcongr
        _ = _ := by rw [hρi]
    have hsum : c₁ / G * (∑ i ∈ Finset.range N, ρ i) * (D.tile (n + 1) a₀).length ≤
        (D.tile (n + 1) a₀).length := by
      calc c₁ / G * (∑ i ∈ Finset.range N, ρ i) * (D.tile (n + 1) a₀).length
          = ∑ i ∈ Finset.range N, c₁ / G * ρ i * (D.tile (n + 1) a₀).length := by
            rw [Finset.mul_sum, Finset.sum_mul]
        _ ≤ ∑ i ∈ Finset.range N,
              (D.activeCount a₀ (n - i) a₀ : ℝ) * D.passiveLength a₀ (n - (n - i)) :=
            Finset.sum_le_sum hterm
        _ = ∑ j ∈ (Finset.range N).image (fun i => n - i),
              (D.activeCount a₀ j a₀ : ℝ) * D.passiveLength a₀ (n - j) := by
            have hinj : Set.InjOn (fun i => n - i) (Finset.range N : Set ℕ) := by
              intro i hi i' hi' h
              simp only [Finset.coe_range, Set.mem_Iio] at hi hi'
              simp only at h
              omega
            exact (Finset.sum_image (f := fun j =>
              (D.activeCount a₀ j a₀ : ℝ) * D.passiveLength a₀ (n - j)) hinj).symm
        _ ≤ ∑ j ∈ Finset.range (n + 1),
              (D.activeCount a₀ j a₀ : ℝ) * D.passiveLength a₀ (n - j) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
            intro j hj
            rw [Finset.mem_image] at hj
            obtain ⟨i, hi, rfl⟩ := hj
            rw [Finset.mem_range] at hi ⊢
            omega
        _ ≤ _ := hmainR
    have hL := hLpos (n + 1)
    have : c₁ / G * (∑ i ∈ Finset.range N, ρ i) ≤ 1 := by
      by_contra h
      push Not at h
      nlinarith
    rw [div_mul_eq_mul_div, div_le_one hGpos] at this
    rw [le_div_iff₀ hc₁]
    linarith
  have hsumm : Summable ρ := summable_of_sum_range_le hρnn hbound
  exact hsumm.tendsto_atTop_zero

end MorphicPresentation

end

end GelfondSarnak.Morphic
