import GelfondSarnak.Morphic.TileFrequenciesProof
import GelfondSarnak.Morphic.PairStatements

/-!
# Unique ergodicity of primitive output systems (proof of `d:integral-pair`, first step)

Paper, Appendix E, proof of `d:return-recoding` and of `d:integral-pair`:
"A primitive nonerasing output system is uniquely ergodic: the same summable boundary
recursion used in Proposition d:tile-frequencies, with no passive block, gives common tile
limits, and long factors are covered by fixed-level tiles with two end errors."

We follow this sentence literally on the one-sided orbit closure.

* For a power `σ^k` in which every letter occurs in every image, every letter is active and
  there are no passive letters, so the oscillation of the tile means tends to zero
  (`tendsto_activeOsc`, the boundary recursion of `d:tile-frequencies`).
* Every segment of a point of the orbit closure is a final piece of a tile, a run of complete
  tiles of a fixed level and an initial piece of a tile (`seg_decomp`).
* Integrating the window counts of these segments against an invariant probability
  (`integral_windowCount_seg`) bounds the measure of every cylinder by the largest and the
  smallest tile mean (`measure_window_le_of_means`, `measure_window_ge_of_means`).

Hence two invariant probabilities have the same cylinder measures and coincide
(`eq_of_invariant_of_primitive`).
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace GelfondSarnak.Morphic

noncomputable section

namespace MorphicPresentation

variable (P : MorphicPresentation)

/-! ### Tiles of a power -/

theorem pow_tile (k : ℕ) (hk : 1 ≤ k) (m : ℕ) (a : P.Letter) :
    (P.pow k hk).tile m a = P.tile (k * m) a := by
  show ((P.pow k hk).letterIter m a).flatMap P.out = _
  rw [pow_letterIter]
  rfl

theorem pow_tileMean (k : ℕ) (hk : 1 ≤ k) (K : ℕ) (Q : (Fin K → ℂ) → Prop) (m : ℕ)
    (a : P.Letter) : (P.pow k hk).tileMean K Q m a = P.tileMean K Q (k * m) a := by
  unfold tileMean
  rw [pow_tile]

/-- In a primitive presentation, every letter occurs in every iterate of order `k * j`,
`j ≥ 1`, where `k` is the primitivity exponent. -/
theorem mem_letterIter_mul (hne : P.Nonerasing) {k : ℕ} (hprim : ∀ a b : P.Letter, b ∈ P.letterIter k a)
    (j : ℕ) (hj : 1 ≤ j) (a b : P.Letter) : b ∈ P.letterIter (k * j) a := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [show k * (i + 1) = k + k * i by ring, letterIter_add, List.mem_flatMap]
  have hne' : P.letterIter (k * i) a ≠ [] :=
    P.iterate_substWord_ne_nil hne.1 (k * i) (List.cons_ne_nil a [])
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hne'
  exact ⟨c, hc, hprim c b⟩

theorem pow_occurrenceClosed (hne : P.Nonerasing) {k : ℕ} (hk : 1 ≤ k)
    (hprim : ∀ a b : P.Letter, b ∈ P.letterIter k a) : (P.pow k hk).OccurrenceClosed := by
  intro m a hm
  refine (P.pow_occurrences_aux k hk m a).trans
    (Eq.trans ?_ (P.pow_occurrences_aux k hk 1 a).symm)
  ext b
  simp only [List.mem_toFinset]
  exact ⟨fun _ => P.mem_letterIter_mul hne hprim 1 le_rfl a b,
    fun _ => P.mem_letterIter_mul hne hprim m hm a b⟩

theorem pow_active (hne : P.Nonerasing) {k : ℕ} (hk : 1 ≤ k)
    (hprim : ∀ a b : P.Letter, b ∈ P.letterIter k a) (a b : P.Letter) :
    (P.pow k hk).Active a b := by
  have h : ∀ a b : P.Letter, (P.pow k hk).Reaches a b := fun a b =>
    ⟨1, le_rfl, by rw [pow_letterIter, mul_one]; exact hprim a b⟩
  exact ⟨h a b, h b a⟩

theorem pow_passiveLength (hne : P.Nonerasing) {k : ℕ} (hk : 1 ≤ k)
    (hprim : ∀ a b : P.Letter, b ∈ P.letterIter k a) (a₀ : P.Letter) (i : ℕ) :
    (P.pow k hk).passiveLength a₀ i = 0 := by
  classical
  unfold passiveLength
  rw [Finset.sum_eq_zero]
  intro c hc
  simp only [Finset.mem_filter, Passive] at hc
  exact absurd (P.pow_active hne hk hprim a₀ c) hc.2.2

/-- Paper, d:tile-frequencies in the primitive case: the oscillation of the tile means of
level `k m` over all letters tends to zero. -/
theorem tendsto_pow_activeOsc (hne : P.Nonerasing) {k : ℕ} (hk : 1 ≤ k)
    (hprim : ∀ a b : P.Letter, b ∈ P.letterIter k a) (K : ℕ) (hK : 1 ≤ K)
    (Q : (Fin K → ℂ) → Prop) :
    Tendsto ((P.pow k hk).activeOsc P.start (P.pow_active hne hk hprim _ _) K Q) atTop
      (𝓝 0) := by
  refine (P.pow k hk).tendsto_activeOsc ⟨P.pow_nonerasing hne k hk,
    P.pow_occurrenceClosed hne hk hprim⟩ _ K hK Q ?_ ?_
  · have h1 : Tendsto (fun m => k * m) atTop atTop :=
      tendsto_id.const_mul_atTop' (by omega)
    have h2 := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (P.unbounded.comp h1)
    refine h2.congr fun m => ?_
    simp only [Function.comp_apply, pow_tile]
    rfl
  · simp only [P.pow_passiveLength hne hk hprim, CharP.cast_eq_zero, zero_div]
    exact tendsto_const_nhds

/-! ### Segments of points of the orbit closure -/

/-- The sum of the lengths of all `n`-tiles, a bound for every single `n`-tile. -/
def tileSum (n : ℕ) : ℕ := ∑ c, (P.tile n c).length

theorem length_tile_le_tileSum (n : ℕ) (c : P.Letter) : (P.tile n c).length ≤ P.tileSum n :=
  Finset.single_le_sum (f := fun c => (P.tile n c).length) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ c)

/-- Every segment of a point of the orbit closure is a final piece of a tile, a run of
complete `n`-tiles and an initial piece of a tile. -/
theorem seg_decomp (x : P.OrbitClosure) (n H : ℕ) :
    ∃ (suf : List ℂ) (mid : List P.Letter) (pre : List ℂ),
      seg x.1 H = suf ++ mid.flatMap (P.tile n) ++ pre ∧ suf.length ≤ P.tileSum n ∧
        pre.length ≤ P.tileSum n := by
  obtain ⟨N, hN, s, hs⟩ := P.exists_segment_infix x.1 x.2 H n
  have hw : P.outWord N = (P.letterIter (N - n) P.start).flatMap (P.tile n) := by
    rw [outWord_eq_tile, show N = n + (N - n) by omega, tile_add, show n + (N - n) - n = N - n by
      omega]
  obtain ⟨suf, mid, pre, h, h1, h2⟩ := drop_take_flatMap_eq (P.tile n) (P.tileSum n)
    (P.length_tile_le_tileSum n) (P.letterIter (N - n) P.start) s H
  exact ⟨suf, mid, pre, by rw [← hs, hw, h], h1, h2⟩

theorem cast_length_flatMap (n : ℕ) (mid : List P.Letter) :
    ((mid.flatMap (P.tile n)).length : ℝ) = (mid.map fun c => ((P.tile n c).length : ℝ)).sum := by
  rw [List.length_flatMap, Nat.cast_list_sum, List.map_map]
  rfl

/-- Pointwise upper bound for the window count of a segment. -/
theorem windowCount_seg_le (hne : P.Nonerasing) (K : ℕ) (hK : 1 ≤ K) (Q : (Fin K → ℂ) → Prop)
    (n : ℕ) (b Lmin : ℝ) (hb : ∀ c, P.tileMean K Q n c ≤ b) (hLmin : 0 < Lmin)
    (hL : ∀ c, Lmin ≤ (P.tile n c).length) (x : P.OrbitClosure) (H : ℕ) :
    (windowCount K Q (seg x.1 H) : ℝ) ≤ (b + K / Lmin) * H + (2 * P.tileSum n + K) := by
  classical
  obtain ⟨suf, mid, pre, hseg, hsuf, hpre⟩ := P.seg_decomp x n H
  set G := mid.flatMap (P.tile n) with hG
  have hH : (H : ℝ) = suf.length + G.length + pre.length := by
    have := congrArg List.length hseg
    rw [seg_length, List.length_append, List.length_append] at this
    exact_mod_cast this
  have e1 : windowCount K Q (seg x.1 H) ≤ suf.length + windowCount K Q G + (K - 1) + pre.length := by
    rw [hseg]
    refine (windowCount_append_le K Q _ _).trans ?_
    have := windowCount_append_le_length K Q suf G
    have := windowCount_le_length K hK Q pre
    omega
  have e2 := windowCount_flatMap_le K hK Q (P.tile n) (fun _ => True) mid
  simp only [if_true] at e2
  have e3 : ((mid.map fun c => windowCount K Q (P.tile n c) + (K - 1)).sum : ℝ) ≤
      (b + K / Lmin) * G.length := by
    rw [Nat.cast_list_sum, List.map_map, P.cast_length_flatMap, ← List.sum_map_mul_left]
    refine List.sum_le_sum fun c _ => ?_
    simp only [Function.comp_apply, Nat.cast_add]
    have hw := P.windowCount_eq_mul_tileMean hne K Q n c
    have hlen : (0 : ℝ) ≤ (P.tile n c).length := Nat.cast_nonneg _
    have hK1 : ((K - 1 : ℕ) : ℝ) ≤ K := by
      rw [Nat.cast_sub hK]; simp
    have hKL : (K : ℝ) ≤ K / Lmin * (P.tile n c).length := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hLmin]
      exact mul_le_mul_of_nonneg_left (hL c) (Nat.cast_nonneg _)
    rw [hw]
    have := mul_le_mul_of_nonneg_left (hb c) hlen
    nlinarith
  have hb0 : 0 ≤ b := (P.tileMean_nonneg K Q n P.start).trans (hb P.start)
  have hc : (0 : ℝ) ≤ b + K / Lmin := by positivity
  have hK1 : ((K - 1 : ℕ) : ℝ) ≤ K := by rw [Nat.cast_sub hK]; simp
  have hsufr : (suf.length : ℝ) ≤ P.tileSum n := by exact_mod_cast hsuf
  have hprer : (pre.length : ℝ) ≤ P.tileSum n := by exact_mod_cast hpre
  have e1' : (windowCount K Q (seg x.1 H) : ℝ) ≤
      suf.length + windowCount K Q G + ((K - 1 : ℕ) : ℝ) + pre.length := by exact_mod_cast e1
  have e2' : (windowCount K Q G : ℝ) ≤
      ((mid.map fun c => windowCount K Q (P.tile n c) + (K - 1)).sum : ℕ) := by exact_mod_cast e2
  have hGH : (G.length : ℝ) ≤ H := by
    rw [hH]; have := Nat.cast_nonneg (α := ℝ) suf.length
    have := Nat.cast_nonneg (α := ℝ) pre.length; linarith
  have := mul_le_mul_of_nonneg_left hGH hc
  linarith

/-- Pointwise lower bound for the window count of a segment. -/
theorem windowCount_seg_ge (hne : P.Nonerasing) (K : ℕ) (hK : 1 ≤ K) (Q : (Fin K → ℂ) → Prop)
    (n : ℕ) (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hb : ∀ c, b ≤ P.tileMean K Q n c)
    (x : P.OrbitClosure) (H : ℕ) :
    b * H - 2 * P.tileSum n ≤ (windowCount K Q (seg x.1 H) : ℝ) := by
  classical
  obtain ⟨suf, mid, pre, hseg, hsuf, hpre⟩ := P.seg_decomp x n H
  set G := mid.flatMap (P.tile n) with hG
  have hH : (H : ℝ) = suf.length + G.length + pre.length := by
    have := congrArg List.length hseg
    rw [seg_length, List.length_append, List.length_append] at this
    exact_mod_cast this
  have e1 : windowCount K Q G ≤ windowCount K Q (seg x.1 H) := by
    rw [hseg]
    exact (windowCount_le_append_right K hK Q _ _).trans' (windowCount_le_append_left K hK Q _ _)
  have e2 := windowCount_flatMap_ge' K hK Q (P.tile n) (fun _ => True) mid
  simp only [if_true] at e2
  have e3 : b * G.length ≤ ((mid.map fun c => windowCount K Q (P.tile n c)).sum : ℝ) := by
    rw [Nat.cast_list_sum, List.map_map, P.cast_length_flatMap, ← List.sum_map_mul_left]
    refine List.sum_le_sum fun c _ => ?_
    simp only [Function.comp_apply]
    rw [P.windowCount_eq_mul_tileMean hne K Q n c]
    have := mul_le_mul_of_nonneg_left (hb c) (Nat.cast_nonneg (α := ℝ) (P.tile n c).length)
    linarith
  have hsufr : (suf.length : ℝ) ≤ P.tileSum n := by exact_mod_cast hsuf
  have hprer : (pre.length : ℝ) ≤ P.tileSum n := by exact_mod_cast hpre
  have e1' : (windowCount K Q G : ℝ) ≤ windowCount K Q (seg x.1 H) := by exact_mod_cast e1
  have e2' : ((mid.map fun c => windowCount K Q (P.tile n c)).sum : ℝ) ≤ windowCount K Q G := by
    exact_mod_cast e2
  have h3 : b * (suf.length + pre.length : ℝ) ≤ 2 * P.tileSum n := by
    have : (suf.length + pre.length : ℝ) ≤ 2 * P.tileSum n := by linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) suf.length, Nat.cast_nonneg (α := ℝ) pre.length]
  have : b * H = b * G.length + b * (suf.length + pre.length) := by rw [hH]; ring
  linarith

/-! ### Integration against invariant probabilities -/

theorem measure_window_le_of_means (hne : P.Nonerasing) (μ : Measure P.OrbitClosure)
    [IsProbabilityMeasure μ] (hT : MeasurePreserving P.orbitShift μ μ) (K : ℕ) (hK : 1 ≤ K)
    (Q : (Fin K → ℂ) → Prop) (n : ℕ) (b Lmin : ℝ) (hb : ∀ c, P.tileMean K Q n c ≤ b)
    (hLmin : 0 < Lmin) (hL : ∀ c, Lmin ≤ (P.tile n c).length) :
    μ.real (P.windowEvent K Q) ≤ b + K / Lmin := by
  refine le_of_linear_bound (c := 2 * P.tileSum n + K) K fun H _ => ?_
  rw [← P.integral_windowCount_seg μ hT K Q H]
  calc ∫ x, (windowCount K Q (seg x.1 H) : ℝ) ∂μ
      ≤ ∫ _x, ((b + K / Lmin) * H + (2 * P.tileSum n + K)) ∂μ :=
        integral_mono (P.integrable_windowCount_seg μ K Q H) (integrable_const _)
          fun x => P.windowCount_seg_le hne K hK Q n b Lmin hb hLmin hL x H
    _ = (b + K / Lmin) * H + (2 * P.tileSum n + K) := by simp

theorem measure_window_ge_of_means (hne : P.Nonerasing) (μ : Measure P.OrbitClosure)
    [IsProbabilityMeasure μ] (hT : MeasurePreserving P.orbitShift μ μ) (K : ℕ) (hK : 1 ≤ K)
    (Q : (Fin K → ℂ) → Prop) (n : ℕ) (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hb : ∀ c, b ≤ P.tileMean K Q n c) :
    b ≤ μ.real (P.windowEvent K Q) := by
  refine ge_of_linear_bound (c := 2 * P.tileSum n) K fun H _ => ?_
  rw [← P.integral_windowCount_seg μ hT K Q H]
  calc b * H - 2 * P.tileSum n = ∫ _x, (b * H - 2 * P.tileSum n) ∂μ := by simp
    _ ≤ ∫ x, (windowCount K Q (seg x.1 H) : ℝ) ∂μ :=
        integral_mono (integrable_const _) (P.integrable_windowCount_seg μ K Q H)
          fun x => P.windowCount_seg_ge hne K hK Q n b hb0 hb1 hb x H

/-! ### Unique ergodicity -/

theorem tile_length_ge_outWord (hne : P.Nonerasing) {k : ℕ}
    (hprim : ∀ a b : P.Letter, b ∈ P.letterIter k a) (j : ℕ) (c : P.Letter) :
    (P.outWord j).length ≤ (P.tile (j + k) c).length := by
  rw [outWord_eq_tile, tile_add]
  exact length_le_of_mem_flatMap _ _ (hprim c P.start)

/-- Paper, proof of `d:return-recoding` (used in `d:integral-pair`): a primitive nonerasing
output system is uniquely ergodic. Any two invariant probabilities on the orbit closure of a
primitive nonerasing presentation coincide. -/
theorem eq_of_invariant_of_primitive (hne : P.Nonerasing) (hprim : P.Primitive)
    (μ μ' : Measure P.OrbitClosure) [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hμ : MeasurePreserving P.orbitShift μ μ) (hμ' : MeasurePreserving P.orbitShift μ' μ') :
    μ = μ' := by
  obtain ⟨k, hk, hpr⟩ := hprim
  -- one inequality between the window measures, for all predicates
  have key : ∀ (ν ν' : Measure P.OrbitClosure) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'],
      MeasurePreserving P.orbitShift ν ν → MeasurePreserving P.orbitShift ν' ν' →
      ∀ (K : ℕ), 1 ≤ K → ∀ Q : (Fin K → ℂ) → Prop,
        ν.real (P.windowEvent K Q) ≤ ν'.real (P.windowEvent K Q) := by
    intro ν ν' _ _ hν hν' K hK Q
    set R := P.pow k hk with hR
    have ha := P.pow_active hne hk hpr P.start P.start
    have hosc := P.tendsto_pow_activeOsc hne hk hpr K hK Q
    -- the lengths of the tiles of level `k (j + 1)` are bounded below
    have hLtend : Tendsto (fun j => ((P.outWord (k * j)).length : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp
        (P.unbounded.comp (tendsto_id.const_mul_atTop' (by omega)))
    have herr : Tendsto (fun j => R.activeOsc P.start ha K Q (j + 1) +
        K / ((P.outWord (k * j)).length : ℝ)) atTop (𝓝 0) := by
      have h1 := hosc.comp (tendsto_add_atTop_nat 1)
      have h2 := hLtend.const_div_atTop (K : ℝ)
      simpa using h1.add h2
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨j, hj, hjpos⟩ := ((herr.eventually (gt_mem_nhds hε)).and
      (hLtend.eventually_gt_atTop 0)).exists
    set n := k * (j + 1) with hn
    set Lmin : ℝ := ((P.outWord (k * j)).length : ℝ)
    have hL : ∀ c, Lmin ≤ (P.tile n c).length := by
      intro c
      have := P.tile_length_ge_outWord hne hpr (k * j) c
      rw [show k * j + k = n by rw [hn]; ring] at this
      exact Nat.cast_le.mpr this
    have hmax : ∀ c, P.tileMean K Q n c ≤ R.meanMax P.start ha K Q (j + 1) := by
      intro c
      exact (P.pow_tileMean k hk K Q (j + 1) c).symm.trans_le
        (R.tileMean_le_meanMax ha K Q (j + 1) (P.pow_active hne hk hpr P.start c))
    have hmin : ∀ c, R.meanMin P.start ha K Q (j + 1) ≤ P.tileMean K Q n c := by
      intro c
      exact (R.meanMin_le_tileMean ha K Q (j + 1) (P.pow_active hne hk hpr P.start c)).trans_eq
        (P.pow_tileMean k hk K Q (j + 1) c)
    have hmin0 : 0 ≤ R.meanMin P.start ha K Q (j + 1) :=
      le_trans (by
        refine Finset.le_inf' _ _ fun c _ => R.tileMean_nonneg K Q (j + 1) c) le_rfl
    have hmin1 : R.meanMin P.start ha K Q (j + 1) ≤ 1 :=
      (R.meanMin_le_tileMean ha K Q (j + 1) ha).trans
        (R.tileMean_le_one (P.pow_nonerasing hne k hk) K hK Q (j + 1) P.start)
    have h1 := P.measure_window_le_of_means hne ν hν K hK Q n _ Lmin hmax hjpos hL
    have h2 := P.measure_window_ge_of_means hne ν' hν' K hK Q n _ hmin0 hmin1 hmin
    have h3 : R.activeOsc P.start ha K Q (j + 1) + K / Lmin < ε := hj
    unfold activeOsc at h3
    linarith
  refine P.eq_of_cyl μ μ' fun K w => ?_
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · have huniv : P.cyl 0 w = Set.univ := by
      ext x; simp [cyl]
    simp [huniv]
  · rw [cyl_eq_windowEvent]
    exact le_antisymm (key μ μ' hμ hμ' K hK _) (key μ' μ hμ' hμ K hK _)

end MorphicPresentation

end

end GelfondSarnak.Morphic
