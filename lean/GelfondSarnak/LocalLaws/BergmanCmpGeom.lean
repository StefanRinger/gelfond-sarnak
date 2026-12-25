import GelfondSarnak.LocalLaws.BergmanCmpRule
import GelfondSarnak.LocalLaws.BergmanCmpTorus
import GelfondSarnak.LocalLaws.FibCells

/-!
# Lifted cells on the two-torus (Lemma `cllt:bgcompare`)

Paper, `pisot-laws.tex`, proof of Lemma `cllt:bgcompare` and Section `cllt:bgmodel`, Paragraph "The
lifted detection rule": "Use `p_h` and (cllt:fibonacci-polygon) at `x̃_h = p_h(n/5)`. Multiply by
five and represent the result by the unique point `(x, y)` of the polygon of the given word in
`[a, h)`. If `x̃_h` is represented in `[0,1)²`, put `(u, v) = 5x̃_h − (x, y)`, an integer pair. Then
the sheet before reading index `h − 1` is `−(v + 3u) (mod 5)`." "A function at height `h` has
possible discontinuities on `O(φ^{2R})` line segments of bounded length on `𝕋²`. This follows from
(cllt:fibonacci-polygon) on scaling the cells by `1/5` and taking `25` copies."

* `bgcDec a h y`: the unique decomposition `y = n + p`, `p` in the polygon of a legal word on
  `[a, h)` (Lemma `cllt:fibonacci-cells`, `fibCellsStatement_holds`);
* `bgcSheetZ n = −(n₁ + 3n₀) mod 5`, `bgcG a h g y = g(word, sheet)`, and the torus readout
  `bgcCell a h g x = bgcG a h g (5 x)`;
* `bgcG_read`: at `y = p_h(v)` the decomposition is the word of `v` on `[a, h)` and the high
  lattice vector of `BgSheetLiftStatement`, so the readout is `g` of the actual
  word and of the sheet (cllt:bgsheet);
* `bgcCell_measurable`, `bgcCell_thick`: measurability and the boundary estimate
  `|Γ_δ| ≤ B φ^{h−a} δ` of the jump set, with `B` absolute.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory Metric GelfondSarnak.PisotNumeration
open scoped goldenRatio

/-! ## Segments -/

/-- The `ε`-thickening of a segment in the sup norm has area at most `16ε(‖q − p‖ + 3ε)`. -/
theorem bgcg_vol_thick_segment (p q : Fin 2 → ℝ) {ε : ℝ} (hε : 0 < ε) :
    volume (thickening ε (segment ℝ p q)) ≤ ENNReal.ofReal (16 * ε * (‖q - p‖ + 3 * ε)) := by
  set N : ℕ := ⌈‖q - p‖ / ε⌉₊ + 1 with hN
  have hN1 : (1 : ℝ) ≤ N := by simp [hN]
  have hNpos : (0 : ℝ) < N := by linarith
  have hNge : ‖q - p‖ / ε ≤ N := by
    have := Nat.le_ceil (‖q - p‖ / ε); simp only [hN, Nat.cast_add, Nat.cast_one]; linarith
  set c : ℕ → Fin 2 → ℝ := fun j => p + ((j : ℝ) / N) • (q - p) with hc
  have hsub : thickening ε (segment ℝ p q) ⊆ ⋃ j ∈ Finset.range (N + 1), ball (c j) (2 * ε) := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_thickening_iff.mp hx
    rw [segment_eq_image'] at hs
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hs
    set j : ℕ := ⌊t * N⌋₊ with hj
    have hjN : j ≤ N := by
      have : t * N ≤ N := by nlinarith
      exact Nat.floor_le_of_le (by exact_mod_cast this) |>.trans (by simp)
    have hj1 : (j : ℝ) ≤ t * N := Nat.floor_le (by positivity)
    have hj2 : t * N < j + 1 := Nat.lt_floor_add_one _
    refine Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
    rw [mem_ball]
    have hd : dist (p + t • (q - p)) (c j) ≤ ε := by
      rw [dist_eq_norm, hc]
      simp only
      rw [show p + t • (q - p) - (p + ((j : ℝ) / N) • (q - p)) = (t - j / N) • (q - p) by
        rw [sub_smul]; abel, norm_smul, Real.norm_eq_abs]
      have h1 : |t - j / N| ≤ 1 / N := by
        rw [abs_le]; constructor
        · have : (j : ℝ) / N ≤ t := by rw [div_le_iff₀ hNpos]; linarith
          have : (0:ℝ) ≤ 1 / N := by positivity
          linarith
        · have h2' : t < (j + 1) / N := by rw [lt_div_iff₀ hNpos]; linarith
          have h3' : ((j : ℝ) + 1) / N = j / N + 1 / N := by ring
          linarith
      calc |t - j / N| * ‖q - p‖ ≤ 1 / N * ‖q - p‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = ‖q - p‖ / N := by ring
        _ ≤ ε := by
            rw [div_le_iff₀ hNpos]
            rw [div_le_iff₀ hε] at hNge
            linarith
    linarith [dist_triangle x (p + t • (q - p)) (c j)]
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  simp_rw [Real.volume_pi_ball _ (by linarith : (0 : ℝ) < 2 * ε)]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp only [Fintype.card_fin]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hN' : (N : ℝ) ≤ ‖q - p‖ / ε + 2 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ ‖q - p‖ / ε by positivity)
    simp only [hN, Nat.cast_add, Nat.cast_one]; linarith
  push_cast
  have : ((N : ℝ) + 1) * (2 * (2 * ε)) ^ 2 ≤ (‖q - p‖ / ε + 3) * (16 * ε ^ 2) := by
    nlinarith [sq_nonneg ε]
  calc ((N : ℝ) + 1) * (2 * (2 * ε)) ^ 2 ≤ (‖q - p‖ / ε + 3) * (16 * ε ^ 2) := this
    _ = 16 * ε * (‖q - p‖ + 3 * ε) := by field_simp

/-! ## The decomposition -/

theorem bgcg_tiling {a h : ℕ} (ha : 2 ≤ a) (hah : a < h) (y : Fin 2 → ℝ) :
    ∃! p : (ℕ → ℕ) × (Fin 2 → ℤ), FibLegalOn p.1 a h ∧ y - fibCastZ p.2 ∈ fibPolygon p.1 a h :=
  (fibCellsStatement_holds.2.2.2.1 a h ha hah).2.1 y

open Classical in
/-- The decomposition `y = n + p` with `p` in the polygon of a legal word on `[a, h)`
(cllt:fibonacci-polygon). -/
def bgcDec (a h : ℕ) (y : Fin 2 → ℝ) : (ℕ → ℕ) × (Fin 2 → ℤ) :=
  if hh : 2 ≤ a ∧ a < h then (bgcg_tiling hh.1 hh.2 y).exists.choose else (fun _ => 0, 0)

theorem bgcDec_spec {a h : ℕ} (ha : 2 ≤ a) (hah : a < h) (y : Fin 2 → ℝ) :
    FibLegalOn (bgcDec a h y).1 a h ∧ y - fibCastZ (bgcDec a h y).2 ∈ fibPolygon (bgcDec a h y).1 a h := by
  unfold bgcDec
  rw [dif_pos ⟨ha, hah⟩]
  exact (bgcg_tiling ha hah y).exists.choose_spec

theorem bgcDec_eq {a h : ℕ} (ha : 2 ≤ a) (hah : a < h) {y : Fin 2 → ℝ} {w : ℕ → ℕ}
    {n : Fin 2 → ℤ} (hw : FibLegalOn w a h) (hn : y - fibCastZ n ∈ fibPolygon w a h) :
    bgcDec a h y = (w, n) :=
  (bgcg_tiling ha hah y).unique (bgcDec_spec ha hah y) ⟨hw, hn⟩

theorem bgcDec_add {a h : ℕ} (ha : 2 ≤ a) (hah : a < h) (y : Fin 2 → ℝ) (m : Fin 2 → ℤ) :
    bgcDec a h (y + fibCastZ m) = ((bgcDec a h y).1, (bgcDec a h y).2 + m) := by
  obtain ⟨hw, hn⟩ := bgcDec_spec ha hah y
  refine bgcDec_eq ha hah hw ?_
  have : y + fibCastZ m - fibCastZ ((bgcDec a h y).2 + m) = y - fibCastZ (bgcDec a h y).2 := by
    funext i; simp only [Pi.sub_apply, Pi.add_apply, fibCastZ]; push_cast; ring
  rw [this]; exact hn

/-- Paper: (cllt:bgsheet). The sheet `−(v + 3u) mod 5` of the integer pair `(u, v)`. -/
def bgcSheetZ (n : Fin 2 → ℤ) : ZMod 5 := -(((n 1 + 3 * n 0 : ℤ)) : ZMod 5)

theorem bgcSheetZ_add_five (n m : Fin 2 → ℤ) : bgcSheetZ (n + fun i => 5 * m i) = bgcSheetZ n := by
  unfold bgcSheetZ
  simp only [Pi.add_apply]
  push_cast
  have h5 : (5 : ZMod 5) = 0 := rfl
  rw [h5]; ring

/-- The lifted cell function on `ℝ²`: `g` of the word and of the sheet of the decomposition. -/
def bgcG (a h : ℕ) (g : (ℕ → ℕ) → ZMod 5 → ℂ) (y : Fin 2 → ℝ) : ℂ :=
  g (bgcDec a h y).1 (bgcSheetZ (bgcDec a h y).2)

theorem bgcG_add_five {a h : ℕ} (ha : 2 ≤ a) (hah : a < h) (g : (ℕ → ℕ) → ZMod 5 → ℂ)
    (y : Fin 2 → ℝ) (m : Fin 2 → ℤ) :
    bgcG a h g (fun i => y i + 5 * m i) = bgcG a h g y := by
  have : (fun i => y i + 5 * (m i : ℝ)) = y + fibCastZ (fun i => 5 * m i) := by
    funext i; simp [fibCastZ]
  unfold bgcG
  rw [this, bgcDec_add ha hah, bgcSheetZ_add_five]

/-- Paper: `cllt:bgcompare`, proof. The readout on `𝕋²` of the lifted cell function at
`5x` ("Multiply by five and represent the result by the unique point of the polygon"). -/
def bgcCell (a h : ℕ) (g : (ℕ → ℕ) → ZMod 5 → ℂ) (x : UnitAddTorus (Fin 2)) : ℂ :=
  bgcG a h g (fun i => 5 * bgcLift x i)

theorem bgcCell_proj {a h : ℕ} (ha : 2 ≤ a) (hah : a < h) (g : (ℕ → ℕ) → ZMod 5 → ℂ)
    (z : Fin 2 → ℝ) : bgcCell a h g (bgcProj z) = bgcG a h g (fun i => 5 * z i) := by
  unfold bgcCell
  obtain ⟨n, hn⟩ := bgcLift_sub (bgcProj z) z rfl
  have : (fun i => 5 * bgcLift (bgcProj z) i) = fun i => (5 * z i) + 5 * ((-n) i : ℤ) := by
    funext i; rw [hn i]; simp only [Pi.neg_apply, Int.cast_neg]; ring
  rw [this, bgcG_add_five ha hah]

/-! ## The integer reading -/

theorem bgcg_word_legal (a h v : ℕ) : FibLegalOn (fibWordOf a h v) a h := by
  have hW := fibCellsStatement_holds.1.1
  refine ⟨fun i => ?_, fun i => ?_, fun i hi => ?_⟩
  · unfold fibWordOf; split_ifs
    · exact (hW v i).1
    · omega
  · unfold fibWordOf
    split_ifs with h1 h2
    · exact (hW v i).2
    · simp
    · simp
    · simp
  · unfold fibWordOf; rw [if_neg (by omega)]

theorem bgcg_low_lt (v a : ℕ) (ha : 2 ≤ a) :
    ∑ i ∈ Finset.range a, fibDigit i v * Nat.fib i < Nat.fib (a - fibDigit a v) := by
  have hW := fibCellsStatement_holds.1
  have key : ∀ a', 2 ≤ a' → ∑ i ∈ Finset.range a', fibDigit i v * Nat.fib i < Nat.fib a' := by
    intro a' ha'
    have hmaps := (hW.2.2.2.2.2 a' ha').1.mapsTo (bgcg_word_legal 2 a' v)
    simp only [Set.mem_Iio] at hmaps
    convert hmaps using 1
    unfold fibWordVal fibWordOf
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 2) ha']
    have h01 : ∑ i ∈ Finset.Ico 0 2, fibDigit i v * Nat.fib i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_Ico] at hi
      obtain ⟨-, hi2⟩ := hi
      interval_cases i
      · simp [(hW.2.1 v).1]
      · simp [(hW.2.1 v).2]
    rw [h01, zero_add]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_Ico] at hi
    rw [if_pos ⟨hi.1, hi.2⟩]
  have hd := (hW.1 v a).1
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with h0 | h1
  · rw [h0, Nat.sub_zero]; exact key a ha
  · rw [h1]
    have hprev : fibDigit (a - 1) v = 0 := by
      have := (hW.1 v (a - 1)).2
      rw [show a - 1 + 1 = a from by omega, h1] at this
      have h' := (hW.1 v (a - 1)).1
      omega
    have hsplit : ∑ i ∈ Finset.range a, fibDigit i v * Nat.fib i =
        ∑ i ∈ Finset.range (a - 1), fibDigit i v * Nat.fib i := by
      rw [show a = a - 1 + 1 from by omega, Finset.sum_range_succ, show a - 1 + 1 - 1 = a - 1 from
        by omega, hprev, zero_mul, add_zero]
    rw [hsplit]
    rcases Nat.lt_or_ge (a - 1) 2 with hlt | hge
    · have : a - 1 = 1 := by omega
      rw [this]; simp [(hW.2.1 v).1]
    · exact key (a - 1) hge

theorem bgcg_zeck_nodup (n : ℕ) : (Nat.zeckendorf n).Nodup := by
  have h := Nat.isZeckendorfRep_zeckendorf n
  unfold List.IsZeckendorfRep at h
  have h2 : (Nat.zeckendorf n).IsChain (fun a b => b + 2 ≤ a) := h.left_of_append
  have h4 : (Nat.zeckendorf n).IsChain (fun a b : ℕ => b < a) := h2.imp fun a b hab => by omega
  have h5 := List.isChain_iff_pairwise.mp h4
  exact h5.imp fun {a b} hab => by omega

theorem bgcg_zeck_sum (n h : ℕ) :
    ((((Nat.zeckendorf n).filter fun i => decide (i < h)).map Nat.fib).sum : ℕ) =
      ∑ i ∈ Finset.range h, fibDigit i n * Nat.fib i := by
  have hnd : ((Nat.zeckendorf n).filter fun i => decide (i < h)).Nodup :=
    (bgcg_zeck_nodup n).filter _
  rw [← List.sum_toFinset _ hnd]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range h) (fun i => i ∈ Nat.zeckendorf n)]
  have h2 : ∑ i ∈ (Finset.range h).filter (fun i => i ∉ Nat.zeckendorf n), fibDigit i n * Nat.fib i
      = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_filter] at hi
    simp [fibDigit, hi.2]
  rw [h2, add_zero]
  have h3 : ((Nat.zeckendorf n).filter fun i => decide (i < h)).toFinset =
      (Finset.range h).filter (fun i => i ∈ Nat.zeckendorf n) := by
    ext i; simp [and_comm]
  rw [h3]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_filter] at hi
  simp [fibDigit, hi.2]

/-- Paper: `cllt:bgmodel`, "The lifted detection rule": at the integer point `p_h(v)` the
decomposition is the word of `v` on `[a, h)` and the high lattice vector `(U, V)`; hence the
lifted cell function reads the actual word and the sheet (cllt:bgsheet). -/
theorem bgcDec_read {a h : ℕ} (ha : 2 ≤ a) (hah : a < h) (v : ℕ) :
    bgcDec a h (fibP h v) = (fibWordOf a h v, ![(bgHighLattice v h).1, (bgHighLattice v h).2]) := by
  have hL := bgSheetLift_holds v h (by omega)
  dsimp only at hL
  obtain ⟨h1, -, h3, h4, -⟩ := hL
  refine bgcDec_eq ha hah (bgcg_word_legal a h v) ?_
  set U := (bgHighLattice v h).1
  set V := (bgHighLattice v h).2
  have e0 : (fibP h v - fibCastZ ![U, V]) 0 = (v : ℝ) * φ ^ (-(h : ℤ)) - U := by
    simp [fibP, fibCastZ]; ring
  have e1 : (fibP h v - fibCastZ ![U, V]) 1 = (v : ℝ) * φ ^ (-(h : ℤ) - 1) - V := by
    simp [fibP, fibCastZ]; ring
  unfold fibPolygon
  simp only [Set.mem_setOf_eq, e0, e1]
  have hlow : ((((Nat.zeckendorf v).filter fun i => decide (i < h)).map Nat.fib).sum : ℝ) =
      ((∑ i ∈ Finset.range h, fibDigit i v * Nat.fib i : ℕ) : ℝ) := by
    rw [← bgcg_zeck_sum]
  rw [h1, hlow]
  have hsplit : ∑ i ∈ Finset.range h, fibDigit i v * Nat.fib i =
      fibWordVal (fibWordOf a h v) a h + ∑ i ∈ Finset.range a, fibDigit i v * Nat.fib i := by
    unfold fibWordVal fibWordOf
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ a) (by omega : a ≤ h),
      add_comm, ← Finset.range_eq_Ico]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_Ico] at hi
    rw [if_pos ⟨hi.1, hi.2⟩]
  have hlt := bgcg_low_lt v a ha
  have hR : fibPolyR (fibWordOf a h v) a = Nat.fib (a - fibDigit a v) := by
    unfold fibPolyR fibWordOf; rw [if_pos ⟨le_rfl, hah⟩]
  have hB : fibPolyB (fibWordOf a h v) h = if bgZeck v (h - 1) then -(1 / φ) else -φ := by
    have hw : fibWordOf a h v (h - 1) = fibDigit (h - 1) v := by
      unfold fibWordOf; rw [if_pos (show a ≤ h - 1 ∧ h - 1 < h by omega)]
    unfold fibPolyB; rw [hw]
    by_cases hz : h - 1 ∈ Nat.zeckendorf v
    · have e1 : fibDigit (h - 1) v = 1 := by simp [fibDigit, hz]
      have e2 : bgZeck v (h - 1) = true := by simp [bgZeck, hz]
      rw [e1, e2, if_neg one_ne_zero, if_pos rfl, one_div]
    · have e1 : fibDigit (h - 1) v = 0 := by simp [fibDigit, hz]
      have e2 : bgZeck v (h - 1) = false := by simp [bgZeck, hz]
      rw [e1, e2, if_pos rfl]; simp
  rw [hsplit, hR, hB]
  push_cast
  refine ⟨?_, ?_, h3.le, h4⟩
  · have : (0 : ℝ) ≤ ((∑ i ∈ Finset.range a, fibDigit i v * Nat.fib i : ℕ) : ℝ) := by positivity
    push_cast at this; linarith
  · have : ((∑ i ∈ Finset.range a, fibDigit i v * Nat.fib i : ℕ) : ℝ) <
        (Nat.fib (a - fibDigit a v) : ℝ) := by exact_mod_cast hlt
    push_cast at this; linarith

/-- The reading of the lifted cell function at `p_h(v)`. -/
theorem bgcG_read {a h : ℕ} (ha : 2 ≤ a) (hah : a < h) (g : (ℕ → ℕ) → ZMod 5 → ℂ) (v : ℕ) :
    bgcG a h g (fibP h v) = g (fibWordOf a h v) (bgcSheetAt v h) := by
  unfold bgcG
  rw [bgcDec_read ha hah]
  rfl

/-- The torus readout at the sample point `p_h(v/5)`. -/
theorem bgcCell_read {a h : ℕ} (ha : 2 ≤ a) (hah : a < h) (g : (ℕ → ℕ) → ZMod 5 → ℂ) (v : ℕ) :
    bgcCell a h g (bgcProj (fun i => fibP h v i / 5)) = g (fibWordOf a h v) (bgcSheetAt v h) := by
  rw [bgcCell_proj ha hah]
  have : (fun i => 5 * (fibP h v i / 5)) = fibP h v := by funext i; ring
  rw [this, bgcG_read ha hah]

/-! ## Measurability: the cell function is a finite sum of indicators -/

theorem bgcg_poly_meas (W : ℕ → ℕ) (a h : ℕ) : MeasurableSet (fibPolygon W a h) := by
  unfold fibPolygon
  have m0 : Measurable fun y : Fin 2 → ℝ => y 0 := measurable_pi_apply 0
  have m1 : Measurable fun y : Fin 2 → ℝ => y 1 := measurable_pi_apply 1
  have hl1 : Measurable fun y : Fin 2 → ℝ => (Nat.fib (h + 1) : ℝ) * y 0 + (Nat.fib h : ℝ) * y 1 :=
    (m0.const_mul _).add (m1.const_mul _)
  have hl2 : Measurable fun y : Fin 2 → ℝ => y 1 - y 0 / φ := m1.sub (m0.div_const _)
  exact (measurableSet_le measurable_const hl1).inter ((measurableSet_lt hl1 measurable_const).inter
    ((measurableSet_le measurable_const hl2).inter (measurableSet_lt hl2 measurable_const)))

/-- The points whose decomposition has the word `W` and the sheet `σ`. -/
def bgcCellSet (a h : ℕ) (W : ℕ → ℕ) (σ : ZMod 5) : Set (Fin 2 → ℝ) :=
  {y | (bgcDec a h y).1 = W ∧ bgcSheetZ (bgcDec a h y).2 = σ}

theorem bgcCellSet_eq {a h : ℕ} (ha : 2 ≤ a) (hah : a < h) {W : ℕ → ℕ} (hW : FibLegalOn W a h)
    (σ : ZMod 5) : bgcCellSet a h W σ =
      ⋃ n : Fin 2 → ℤ, {y | bgcSheetZ n = σ ∧ y - fibCastZ n ∈ fibPolygon W a h} := by
  ext y
  simp only [bgcCellSet, Set.mem_setOf_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(bgcDec a h y).2, h2, ?_⟩
    have := (bgcDec_spec ha hah y).2
    rw [h1] at this; exact this
  · rintro ⟨n, hn1, hn2⟩
    rw [bgcDec_eq ha hah hW hn2]
    exact ⟨rfl, hn1⟩

theorem bgcCellSet_meas {a h : ℕ} (ha : 2 ≤ a) (hah : a < h) (W : ℕ → ℕ) (σ : ZMod 5) :
    MeasurableSet (bgcCellSet a h W σ) := by
  by_cases hW : FibLegalOn W a h
  · rw [bgcCellSet_eq ha hah hW]
    refine MeasurableSet.iUnion fun n => ?_
    by_cases hs : bgcSheetZ n = σ
    · simp only [hs, true_and]
      exact (bgcg_poly_meas W a h).preimage (measurable_id.sub_const _)
    · simp [hs]
  · have : bgcCellSet a h W σ = ∅ := by
      ext y
      simp only [bgcCellSet, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro h1
      exact absurd (h1 ▸ (bgcDec_spec ha hah y).1) hW
    rw [this]; exact MeasurableSet.empty

theorem bgcg_shape : ∃ C : ℝ, 0 < C ∧ ∀ a h, 2 ≤ a → a < h →
    {w | FibLegalOn w a h}.Finite ∧
    (({w | FibLegalOn w a h}.ncard : ℕ) : ℝ) ≤ C * φ ^ (h - a) ∧
    ∀ w, FibLegalOn w a h →
      (∀ y ∈ fibPolygon w a h, ‖y‖ ≤ C) ∧
      ∃ e : Fin 4 → (Fin 2 → ℝ) × (Fin 2 → ℝ),
        frontier (fibPolygon w a h) = ⋃ k, segment ℝ (e k).1 (e k).2 ∧
        ∀ k, ‖(e k).1 - (e k).2‖ ≤ C :=
  fibCellsStatement_holds.2.2.2.2.1

open Classical in
/-- The finite set of legal words on `[a, h)`. -/
def bgcWords (a h : ℕ) : Finset (ℕ → ℕ) :=
  if hh : 2 ≤ a ∧ a < h then
    ((bgcg_shape.choose_spec.2 a h hh.1 hh.2).1).toFinset else ∅

theorem mem_bgcWords {a h : ℕ} (ha : 2 ≤ a) (hah : a < h) {W : ℕ → ℕ} :
    W ∈ bgcWords a h ↔ FibLegalOn W a h := by
  unfold bgcWords
  rw [dif_pos ⟨ha, hah⟩, Set.Finite.mem_toFinset, Set.mem_setOf_eq]

theorem bgcWords_card {a h : ℕ} (ha : 2 ≤ a) (hah : a < h) :
    ((bgcWords a h).card : ℝ) ≤ bgcg_shape.choose * φ ^ (h - a) := by
  have h1 := (bgcg_shape.choose_spec.2 a h ha hah).2.1
  unfold bgcWords
  rw [dif_pos ⟨ha, hah⟩, ← Set.ncard_eq_toFinset_card _ (bgcg_shape.choose_spec.2 a h ha hah).1]
  exact h1

theorem bgcG_eq_sum {a h : ℕ} (ha : 2 ≤ a) (hah : a < h) (g : (ℕ → ℕ) → ZMod 5 → ℂ)
    (y : Fin 2 → ℝ) : bgcG a h g y =
      ∑ W ∈ bgcWords a h, ∑ σ : ZMod 5, (bgcCellSet a h W σ).indicator (fun _ => g W σ) y := by
  have hmem : (bgcDec a h y).1 ∈ bgcWords a h :=
    (mem_bgcWords ha hah).mpr (bgcDec_spec ha hah y).1
  rw [Finset.sum_eq_single_of_mem _ hmem]
  · rw [Finset.sum_eq_single (bgcSheetZ (bgcDec a h y).2)]
    · rw [Set.indicator_of_mem (show y ∈ bgcCellSet a h _ _ from ⟨rfl, rfl⟩)]; rfl
    · intro σ _ hσ
      rw [Set.indicator_of_notMem]
      intro hy; exact hσ hy.2.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro W _ hW
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [Set.indicator_of_notMem]
    intro hy; exact hW hy.1.symm

theorem bgcG_meas {a h : ℕ} (ha : 2 ≤ a) (hah : a < h) (g : (ℕ → ℕ) → ZMod 5 → ℂ) :
    Measurable (bgcG a h g) := by
  have : bgcG a h g = fun y => ∑ W ∈ bgcWords a h, ∑ σ : ZMod 5,
      (bgcCellSet a h W σ).indicator (fun _ => g W σ) y := funext (bgcG_eq_sum ha hah g)
  rw [this]
  exact Finset.measurable_sum _ fun W _ => Finset.measurable_sum _ fun σ _ =>
    measurable_const.indicator (bgcCellSet_meas ha hah W σ)

theorem bgcCell_meas {a h : ℕ} (ha : 2 ≤ a) (hah : a < h) (g : (ℕ → ℕ) → ZMod 5 → ℂ) :
    Measurable (bgcCell a h g) := by
  unfold bgcCell
  refine (bgcG_meas ha hah g).comp ?_
  exact measurable_pi_iff.mpr fun i => ((measurable_pi_apply i).comp bgcLift_measurable).const_mul 5

theorem bgcCell_norm_le {a h : ℕ} {g : (ℕ → ℕ) → ZMod 5 → ℂ} (hg : ∀ W σ, ‖g W σ‖ ≤ 1)
    (x : UnitAddTorus (Fin 2)) : ‖bgcCell a h g x‖ ≤ 1 := hg _ _

/-! ## The jump set -/

/-- The union of the frontiers of all lifted cells. -/
def bgcFr (a h : ℕ) : Set (Fin 2 → ℝ) :=
  {y | ∃ W, FibLegalOn W a h ∧ ∃ n : Fin 2 → ℤ, y - fibCastZ n ∈ frontier (fibPolygon W a h)}

theorem bgcFr_add {a h : ℕ} {y : Fin 2 → ℝ} (hy : y ∈ bgcFr a h) (k : Fin 2 → ℤ) :
    y + fibCastZ k ∈ bgcFr a h := by
  obtain ⟨W, hW, n, hn⟩ := hy
  refine ⟨W, hW, n + k, ?_⟩
  have : y + fibCastZ k - fibCastZ (n + k) = y - fibCastZ n := by
    funext i; simp only [Pi.sub_apply, Pi.add_apply, fibCastZ]; push_cast; ring
  rw [this]; exact hn

theorem bgcG_loc {a h : ℕ} (ha : 2 ≤ a) (hah : a < h) (g : (ℕ → ℕ) → ZMod 5 → ℂ)
    {y : Fin 2 → ℝ} (hy : y ∉ bgcFr a h) :
    ∃ ε > 0, ∀ y' : Fin 2 → ℝ, (∀ m, |y' m - y m| < ε) → bgcG a h g y' = bgcG a h g y := by
  obtain ⟨hW, hn⟩ := bgcDec_spec ha hah y
  have hint : y - fibCastZ (bgcDec a h y).2 ∈ interior (fibPolygon (bgcDec a h y).1 a h) := by
    by_contra hc
    exact hy ⟨_, hW, _, ⟨subset_closure hn, hc⟩⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hint
  refine ⟨ε, hε, fun y' hy' => ?_⟩
  have hmem : y' - fibCastZ (bgcDec a h y).2 ∈ fibPolygon (bgcDec a h y).1 a h := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro m
    simp only [Pi.sub_apply, Real.dist_eq]
    rw [show y' m - fibCastZ (bgcDec a h y).2 m - (y m - fibCastZ (bgcDec a h y).2 m) =
      y' m - y m by ring]
    exact hy' m
  unfold bgcG
  rw [bgcDec_eq ha hah hW hmem]

theorem bgcCell_jump_sub {a h : ℕ} (ha : 2 ≤ a) (hah : a < h) (g : (ℕ → ℕ) → ZMod 5 → ℂ) :
    bgcJump (bgcCell a h g) ⊆ {x | (fun i => 5 * bgcLift x i) ∈ bgcFr a h} := by
  intro x hx
  by_contra hc
  obtain ⟨ε, hε, hloc⟩ := bgcG_loc ha hah g hc
  have := bgct_not_jump (f := bgcCell a h g) (F := fun z => bgcG a h g (fun i => 5 * z i))
    (fun z => bgcCell_proj ha hah g z) (bgcLift x) (ε := ε / 5) (by positivity)
    (fun y' hy' => hloc _ fun m => by
      rw [show 5 * y' m - 5 * bgcLift x m = 5 * (y' m - bgcLift x m) by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 5)]
      linarith [hy' m])
  rw [bgcProj_liftT] at this
  exact this hx

/-- Paper: `cllt:bgcompare`, proof: "A function at height `h` has possible discontinuities on
`O(φ^{2R})` line segments of bounded length on `𝕋²`." The boundary estimate
`|Γ_δ| ≤ B₀ φ^{h−a} δ` for the jump set of a cell function with window `[a, h)`. -/
theorem bgcCell_thick : ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ a h : ℕ, 2 ≤ a → a < h →
    ∀ (g : (ℕ → ℕ) → ZMod 5 → ℂ) (δ : ℝ), 0 < δ → δ ≤ 1 / 8 →
      volume (thickening δ (bgcJump (bgcCell a h g))) ≤
        ENNReal.ofReal (B₀ * φ ^ (h - a) * δ) := by
  obtain ⟨C, hC, hS⟩ := bgcg_shape
  set N0 : ℕ := ⌈C⌉₊ + 6 with hN0
  set B₀ : ℝ := C * (2 * N0 + 1) ^ 2 * 64 * (C + 1) with hB₀
  refine ⟨B₀, by positivity, fun a h ha hah g δ hδ hδ8 => ?_⟩
  obtain ⟨hfin, hcard, hW⟩ := hS a h ha hah
  have hE : ∀ W, FibLegalOn W a h → ∃ e : Fin 4 → (Fin 2 → ℝ) × (Fin 2 → ℝ),
      frontier (fibPolygon W a h) = ⋃ k, segment ℝ (e k).1 (e k).2 ∧
        ∀ k, ‖(e k).1 - (e k).2‖ ≤ C := fun W hw => (hW W hw).2
  choose! e he using hE
  set Wset := hfin.toFinset
  set Nbox : Finset (Fin 2 → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(N0 : ℤ)) N0
  set I := Wset ×ˢ Nbox ×ˢ (Finset.univ : Finset (Fin 4))
  set seg : (ℕ → ℕ) × (Fin 2 → ℤ) × Fin 4 → Set (Fin 2 → ℝ) := fun t =>
    thickening δ (segment ℝ (fun i => ((e t.1 t.2.2).1 i + t.2.1 i) / 5)
      (fun i => ((e t.1 t.2.2).2 i + t.2.1 i) / 5))
  have hmeas : MeasurableSet (thickening δ (bgcJump (bgcCell a h g))) :=
    isOpen_thickening.measurableSet
  rw [bgct_volume_torus hmeas]
  have hsub : bgcProj ⁻¹' thickening δ (bgcJump (bgcCell a h g)) ∩
      Set.univ.pi (fun _ : Fin 2 => Set.Ico (0 : ℝ) 1) ⊆ ⋃ t ∈ I, seg t := by
    rintro z' ⟨hz1, hz2⟩
    obtain ⟨x, hx, hdx⟩ := mem_thickening_iff.mp hz1
    have hx' := bgcCell_jump_sub ha hah g hx
    simp only [Set.mem_setOf_eq] at hx'
    obtain ⟨y', hy'1, hy'2⟩ := bgct_near_lift z' x
    have hdx' : dist x (bgcProj z') < δ := by rw [dist_comm]; exact hdx
    obtain ⟨k, hk⟩ := bgcLift_sub x y' hy'1
    have h5 : (fun i => 5 * y' i) ∈ bgcFr a h := by
      have := bgcFr_add hx' (fun i => 5 * k i)
      convert this using 1
      funext i; simp only [Pi.add_apply, fibCastZ, hk i]; push_cast; ring
    obtain ⟨W, hWl, n, hn⟩ := h5
    have hWs : W ∈ Wset := hfin.mem_toFinset.mpr hWl
    have hcl : ∀ m, |5 * y' m - n m| ≤ C := by
      intro m
      have h1 : (fun i => 5 * y' i) - fibCastZ n ∈ closure (fibPolygon W a h) :=
        frontier_subset_closure hn
      have h2 : closure (fibPolygon W a h) ⊆ Metric.closedBall 0 C :=
        Metric.isClosed_closedBall.closure_subset_iff.mpr fun y hy => by
          rw [Metric.mem_closedBall, dist_zero_right]; exact (hW W hWl).1 y hy
      have h3 := h2 h1
      rw [Metric.mem_closedBall, dist_zero_right] at h3
      have h4 := (norm_le_pi_norm ((fun i => 5 * y' i) - fibCastZ n) m).trans h3
      simpa [fibCastZ, Real.norm_eq_abs] using h4
    have hnb : n ∈ Nbox := by
      refine Fintype.mem_piFinset.mpr fun m => Finset.mem_Icc.mpr ?_
      have hzm := (Set.mem_univ_pi.mp hz2) m
      have hym := hy'2 m
      have hC' : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
      have hab := abs_le.mp (hcl m)
      have hab2 := abs_le.mp hym
      rw [Set.mem_Ico] at hzm
      have e1 : ((n m : ℤ) : ℝ) ≤ N0 := by
        simp only [hN0, Nat.cast_add, Nat.cast_ofNat]; nlinarith
      have e2 : -(N0 : ℝ) ≤ ((n m : ℤ) : ℝ) := by
        simp only [hN0, Nat.cast_add, Nat.cast_ofNat]; nlinarith
      constructor
      · exact_mod_cast e2
      · exact_mod_cast e1
    rw [(he W hWl).1, Set.mem_iUnion] at hn
    obtain ⟨kk, hkk⟩ := hn
    refine Set.mem_biUnion (x := (W, n, kk))
      (Finset.mem_product.mpr ⟨hWs, Finset.mem_product.mpr ⟨hnb, Finset.mem_univ _⟩⟩) ?_
    refine mem_thickening_iff.mpr ⟨y', ?_, ?_⟩
    · obtain ⟨α, β, hα, hβ, hαβ, hv⟩ := hkk
      refine ⟨α, β, hα, hβ, hαβ, ?_⟩
      funext i
      have hvi := congrFun hv i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, fibCastZ] at hvi ⊢
      have : y' i = (5 * y' i - n i + n i) / 5 := by ring
      rw [this, ← hvi]
      field_simp
      linear_combination (↑(n i) : ℝ) * hαβ
    · rw [dist_pi_lt_iff hδ]
      intro m
      rw [Real.dist_eq, abs_sub_comm]
      exact lt_of_le_of_lt (hy'2 m) hdx'
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le I seg).trans ?_)
  have hseg : ∀ t ∈ I, volume (seg t) ≤ ENNReal.ofReal (16 * δ * (C + 1)) := by
    intro t ht
    have ht1 : FibLegalOn t.1 a h := hfin.mem_toFinset.mp (Finset.mem_product.mp ht).1
    refine (bgcg_vol_thick_segment _ _ hδ).trans (ENNReal.ofReal_le_ofReal ?_)
    have hl := (he t.1 ht1).2 t.2.2
    have : ‖(fun i => ((e t.1 t.2.2).2 i + t.2.1 i) / 5) -
        (fun i => ((e t.1 t.2.2).1 i + t.2.1 i) / 5)‖ ≤ C := by
      have : (fun i => ((e t.1 t.2.2).2 i + t.2.1 i) / 5) -
          (fun i => ((e t.1 t.2.2).1 i + t.2.1 i) / 5) =
          (1 / 5 : ℝ) • ((e t.1 t.2.2).2 - (e t.1 t.2.2).1) := by
        funext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [this, norm_smul, norm_sub_rev]
      have : ‖(1 / 5 : ℝ)‖ = 1 / 5 := by norm_num
      rw [this]; nlinarith [norm_nonneg ((e t.1 t.2.2).1 - (e t.1 t.2.2).2)]
    nlinarith
  refine (Finset.sum_le_card_nsmul _ _ _ hseg).trans ?_
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hIc : (I.card : ℝ) = Wset.card * ((2 * N0 + 1) ^ 2 * 4) := by
    simp only [I, Finset.card_product, Finset.card_univ, Fintype.card_fin, Nbox,
      Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    rw [show ((N0 : ℤ) + 1 - -(N0 : ℤ)).toNat = 2 * N0 + 1 by omega]
    push_cast; ring
  have hWc : (Wset.card : ℝ) ≤ C * φ ^ (h - a) := by
    rw [← Set.ncard_eq_toFinset_card _ hfin]; exact hcard
  rw [hIc]
  have hφ : 0 < φ ^ (h - a) := pow_pos Real.goldenRatio_pos _
  have : (Wset.card : ℝ) * ((2 * N0 + 1) ^ 2 * 4) * (16 * δ * (C + 1)) ≤
      C * φ ^ (h - a) * ((2 * N0 + 1) ^ 2 * 4) * (16 * δ * (C + 1)) := by
    gcongr
  calc (Wset.card : ℝ) * ((2 * N0 + 1) ^ 2 * 4) * (16 * δ * (C + 1)) ≤
      C * φ ^ (h - a) * ((2 * N0 + 1) ^ 2 * 4) * (16 * δ * (C + 1)) := this
    _ = B₀ * φ ^ (h - a) * δ := by rw [hB₀]; ring

end GelfondSarnak.LocalLaws
