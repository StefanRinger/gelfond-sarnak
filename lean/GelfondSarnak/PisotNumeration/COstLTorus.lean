import GelfondSarnak.PisotNumeration.COstLGrid
import GelfondSarnak.PisotNumeration.COstMain
import Mathlib.Analysis.Convex.PathConnected

/-!
# Ostrowski local estimate: stability of an intermediate window

Paper, c:ostrowski-local (proof): "For an intermediate window use squares along
c:ostrowski-cell; their area is `O((q_{h_r}/q_{h_{r−1}})Δ) = O(σ)`, and each has mass `O(Δ²)` by
the preceding lemma."

* `costl_frontier_near`: a segment from a point of `C` to a point outside `C` meets the
  frontier of `C`;
* `costl_torus_digits`: if `L_h x` is not within `δ` of a cell frontier (modulo `ℤ²`) and
  `L_h x' − L_h x` is within `δ` of `ℤ²`, then `x` and `x'` have the same digits on `[lo, h)`;
* `costlNearB`: the `δ`-neighbourhood of the cell frontiers on `𝕋²`;
* `costl_count_nearB`: the proportion of `t ∈ [1, T]` with `y₀ + t W` in it is at most
  `K C_b (q_h/q_lo)(δ + 2Δ)/Δ²` if squares of side in `[Δ, 2Δ]` have `t`-mass at most `K`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset MeasureTheory

variable {a : ℕ → ℕ} {A : ℕ}

/-- A segment from a point of `C` to a point outside `C` meets the frontier of `C`. -/
lemma costl_frontier_near {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}
    {p η : E} (hp : p ∈ C) (hq : p + η ∉ C) : ∃ z ∈ frontier C, ‖z - p‖ ≤ ‖η‖ := by
  by_contra hc
  push Not at hc
  set S := segment ℝ p (p + η) with hS
  have hnear : ∀ z ∈ S, ‖z - p‖ ≤ ‖η‖ := by
    intro z hz
    rw [hS, segment_eq_image'] at hz
    obtain ⟨θ, hθ, rfl⟩ := hz
    rw [add_sub_cancel_left, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hθ.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hθ.2
  have hSf : ∀ z ∈ S, z ∉ frontier C := fun z hz hzf => absurd (hnear z hz) (not_le.2 (hc z hzf))
  have hsub : S ⊆ interior C ∪ (closure C)ᶜ := by
    intro z hz
    by_cases hzc : z ∈ closure C
    · left
      by_contra hzi
      exact hSf z hz ⟨hzc, hzi⟩
    · right; exact hzc
  have hpS : p ∈ S := left_mem_segment ℝ p (p + η)
  have hpi : p ∈ interior C := by
    by_contra hpi
    exact hSf p hpS ⟨subset_closure hp, hpi⟩
  have hdisj : Disjoint (interior C) (closure C)ᶜ :=
    Set.disjoint_compl_right_iff_subset.2 (interior_subset.trans subset_closure)
  have hall := (convex_segment p (p + η)).isPreconnected.subset_left_of_subset_union
    isOpen_interior isClosed_closure.isOpen_compl hdisj hsub ⟨p, hpS, hpi⟩
  exact hq (interior_subset (hall (right_mem_segment ℝ p (p + η))))

lemma costl_castZ2_add (n m : Fin 2 → ℤ) : castZ2 (n + m) = castZ2 n + castZ2 m := by
  funext i; simp [castZ2]

lemma costl_castZ2_sub (n m : Fin 2 → ℤ) : castZ2 (n - m) = castZ2 n - castZ2 m := by
  funext i; simp [castZ2]

/-- The `δ`-neighbourhood of the frontiers of the level-`(lo, h)` torus cells, on `ℝ²`
(periodic). -/
def costlNearB (a : ℕ → ℕ) (lo h : ℕ) (δ : ℝ) : Set (Fin 2 → ℝ) :=
  {y | ∃ M ∈ topWords a lo h, ∃ n : Fin 2 → ℤ,
    y - castZ2 n ∈ Metric.thickening δ (frontier (torusCell a lo h M))}

/-- Paper, c:ostrowski-cell: the digits on `[lo, h)` are stable under shifts of `L_h x` by
less than `δ` (modulo `ℤ²`) when `L_h x` is not `δ`-near a cell frontier. -/
lemma costl_torus_digits (hb : Bounded a A) {lo h : ℕ} (hlo : 1 ≤ lo) (hlh : lo < h)
    {x x' δ : ℝ} {n : Fin 2 → ℤ} (hη : ‖x' • lvec a h - x • lvec a h - castZ2 n‖ < δ)
    (hx : x • lvec a h ∉ costlNearB a lo h δ) :
    ∀ i, lo ≤ i → i < h → circDigit a i x' = circDigit a i x := by
  have htil := cost_det_cell_tiling a A hb lo h hlo hlh
  obtain ⟨M, ⟨hM, n₀, hn₀⟩, -⟩ := htil.1 (x • lvec a h)
  set p := x • lvec a h - castZ2 n₀ with hp
  set η := x' • lvec a h - x • lvec a h - castZ2 n with hηdef
  have hpη : p + η = x' • lvec a h - castZ2 (n₀ + n) := by
    rw [hp, hηdef, costl_castZ2_add]; abel
  have hin : p + η ∈ torusCell a lo h M := by
    by_contra hout
    obtain ⟨z, hzf, hz⟩ := costl_frontier_near hn₀ hout
    apply hx
    refine ⟨M, hM, n₀, Metric.mem_thickening_iff.2 ⟨z, hzf, ?_⟩⟩
    rw [dist_comm, dist_eq_norm]
    exact lt_of_le_of_lt hz hη
  rw [hpη] at hin
  have h1 := ((htil.2 x' M hM).1 ⟨n₀ + n, hin⟩)
  have h2 := ((htil.2 x M hM).1 ⟨n₀, hn₀⟩)
  intro i hi1 hi2
  rw [h1 i hi1 hi2, h2 i hi1 hi2]

/-- The words on `[lo, h)` agree under the hypotheses of `costl_torus_digits`. -/
lemma costl_torus_word (hb : Bounded a A) {lo h : ℕ} (hlo : 1 ≤ lo) (hlh : lo < h)
    {x x' δ : ℝ} {n : Fin 2 → ℤ} (hη : ‖x' • lvec a h - x • lvec a h - castZ2 n‖ < δ)
    (hx : x • lvec a h ∉ costlNearB a lo h δ) : costlWord a lo h x' = costlWord a lo h x := by
  unfold costlWord
  refine List.map_congr_left fun j hj => ?_
  rw [List.mem_range] at hj
  exact costl_torus_digits hb hlo hlh hη hx (lo + j) (by omega) (by omega)

lemma costl_nearB_periodic {lo h : ℕ} {δ : ℝ} {y : Fin 2 → ℝ} (hy : y ∈ costlNearB a lo h δ)
    (m : Fin 2 → ℤ) : y - castZ2 m ∈ costlNearB a lo h δ := by
  obtain ⟨M, hM, n, hn⟩ := hy
  refine ⟨M, hM, n - m, ?_⟩
  rw [costl_castZ2_sub]
  convert hn using 1
  abel

/-- The `ρ`-neighbourhood of `costlNearB δ` lies in `costlNearB (δ + ρ)`. -/
lemma costl_nearB_mono {lo h : ℕ} {δ ρ : ℝ} {y z : Fin 2 → ℝ} (hz : z ∈ costlNearB a lo h δ)
    (hyz : ∀ i, |y i - z i| < ρ) : y ∈ costlNearB a lo h (δ + ρ) := by
  obtain ⟨M, hM, n, hn⟩ := hz
  obtain ⟨w, hw, hdw⟩ := Metric.mem_thickening_iff.1 hn
  refine ⟨M, hM, n, Metric.mem_thickening_iff.2 ⟨w, hw, ?_⟩⟩
  have hρ : 0 < ρ := lt_of_le_of_lt (abs_nonneg _) (hyz 0)
  have hd : dist (y - castZ2 n) (z - castZ2 n) < ρ := by
    rw [dist_sub_right, dist_pi_lt_iff hρ]
    intro i; rw [Real.dist_eq]; exact hyz i
  calc dist (y - castZ2 n) w ≤ dist (y - castZ2 n) (z - castZ2 n) + dist (z - castZ2 n) w :=
        dist_triangle _ _ _
    _ < ρ + δ := add_lt_add hd hdw
    _ = δ + ρ := add_comm _ _

lemma costl_mesh_bounds {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ : Δ ≤ 1 / 2) :
    0 < ⌊1 / Δ⌋₊ ∧ Δ ≤ 1 / (⌊1 / Δ⌋₊ : ℝ) ∧ 1 / (⌊1 / Δ⌋₊ : ℝ) ≤ 2 * Δ ∧
      (⌊1 / Δ⌋₊ : ℝ) ≤ 1 / Δ := by
  have h2 : 2 ≤ 1 / Δ := by rw [le_div_iff₀ hΔ0]; linarith
  have hfl := Nat.floor_le (show 0 ≤ 1 / Δ by positivity)
  have hfl2 := Nat.lt_floor_add_one (1 / Δ)
  have hn1 : (1 : ℝ) ≤ ⌊1 / Δ⌋₊ := by
    have : (1 : ℝ) < ⌊1 / Δ⌋₊ + 1 := by linarith
    have h1 : 1 ≤ ⌊1 / Δ⌋₊ := Nat.le_floor (by rw [Nat.cast_one]; linarith)
    exact_mod_cast h1
  have hn0 : (0 : ℝ) < ⌊1 / Δ⌋₊ := by linarith
  refine ⟨by exact_mod_cast hn0, ?_, ?_, hfl⟩
  · rw [le_div_iff₀ hn0]
    calc Δ * ⌊1 / Δ⌋₊ ≤ Δ * (1 / Δ) := mul_le_mul_of_nonneg_left hfl hΔ0.le
      _ = 1 := by field_simp
  · rw [div_le_iff₀ hn0]
    have : 1 / Δ - 1 ≥ 1 / (2 * Δ) := by
      rw [ge_iff_le, div_le_iff₀ (by positivity)]
      have : (1 / Δ - 1) * (2 * Δ) = 2 - 2 * Δ := by field_simp
      rw [this]; linarith
    have h3 : 1 / (2 * Δ) < ⌊1 / Δ⌋₊ := by linarith
    rw [div_lt_iff₀ (by positivity)] at h3
    linarith

open Classical in
/-- Paper, c:ostrowski-local (proof): the proportion of `t ∈ [1, T]` with `y₀ + t W` within
`δ` of a cell frontier, if every square of side `1/n ∈ [Δ, 2Δ]` (`n = ⌊1/Δ⌋`) has `t`-mass at
most `K`. -/
lemma costl_count_nearB (hb : Bounded a A) {lo h : ℕ} (hlo : 1 ≤ lo) (hlh : lo < h)
    {T : ℕ} (hT : 0 < T) {Δ δ K : ℝ} (hΔ0 : 0 < Δ) (hΔ : Δ ≤ 1 / 2) (hδ : 0 < δ) (hK : 0 ≤ K)
    (W y₀ : Fin 2 → ℝ)
    (hsq : ∀ y : Fin 2 → ℝ, (((Icc 1 T).filter (fun t : ℕ => ∀ k : Fin 2,
        Int.fract ((t : ℝ) * W k - y k) < 1 / (⌊1 / Δ⌋₊ : ℝ))).card : ℝ) / T ≤ K) :
    (((Icc 1 T).filter (fun t : ℕ => y₀ + (t : ℝ) • W ∈ costlNearB a lo h δ)).card : ℝ) / T ≤
      K * (88 * (A + 7) + 1) * (q a h / q a lo) * (δ + 2 * Δ) / Δ ^ 2 := by
  obtain ⟨hn, hu1, hu2, hnle⟩ := costl_mesh_bounds hΔ0 hΔ
  set n := ⌊1 / Δ⌋₊ with hndef
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  set S := costlNearB a lo h δ with hS
  set p : ℕ → Fin 2 → ℝ := fun t i => Int.fract ((y₀ + (t : ℝ) • W) i) with hp
  set Bad := univ.filter (fun k : Fin 2 → Fin n => (costlCube n k ∩ S).Nonempty) with hBad
  -- the points in `S` are counted by the bad cubes
  have h1 : ((Icc 1 T).filter (fun t : ℕ => y₀ + (t : ℝ) • W ∈ S)).card ≤
      ((Icc 1 T).filter (fun t => p t ∈ S)).card := by
    refine card_le_card fun t ht => ?_
    obtain ⟨ht1, ht2⟩ := mem_filter.1 ht
    refine mem_filter.2 ⟨ht1, ?_⟩
    have := costl_nearB_periodic ht2 (fun i => ⌊(y₀ + (t : ℝ) • W) i⌋)
    convert this using 1
    funext i; simp only [hp, castZ2, Pi.sub_apply]; rfl
  have h2 := costl_count_cubes (Icc 1 T) hn p (fun t => costl_fract_mem_unit _) S
  have hk : ∀ k : Fin 2 → Fin n, (((Icc 1 T).filter (fun t => p t ∈ costlCube n k)).card : ℝ) ≤
      K * T := by
    intro k
    have h := hsq (fun i => ((k i : ℕ) : ℝ) / n - y₀ i)
    rw [div_le_iff₀ hT0] at h
    refine le_trans ?_ h
    have : ((Icc 1 T).filter (fun t => p t ∈ costlCube n k)) ⊆ (Icc 1 T).filter
        (fun t : ℕ => ∀ i : Fin 2, Int.fract ((t : ℝ) * W i - (((k i : ℕ) : ℝ) / n - y₀ i)) <
          1 / (n : ℝ)) := by
      intro t ht
      obtain ⟨ht1, ht2⟩ := mem_filter.1 ht
      refine mem_filter.2 ⟨ht1, fun i => ?_⟩
      have hmem : p t i ∈ Set.Ico (((k i : ℕ) : ℝ) / n) (((k i : ℕ) : ℝ) / n + 1 / n) := by
        have := ht2 i (Set.mem_univ i)
        simpa [add_div] using this
      have := costl_fract_mem (by positivity) hmem
      convert this using 2
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    exact_mod_cast card_le_card this
  -- the number of bad cubes
  have hvol := costl_card_bad_cubes (ι := Fin 2) hn S
  have hvol2 : volume {y : Fin 2 → ℝ | y ∈ costlUnit ∧ ∃ z ∈ S, ∀ i, |y i - z i| < 1 / n} ≤
      ENNReal.ofReal ((88 * (A + 7) + 1) * (q a h / q a lo) * (δ + 1 / n)) := by
    refine le_trans (measure_mono ?_) (cost_cell_boundary hb hlo hlh (by positivity))
    rintro y ⟨hy, z, hz, hyz⟩
    exact ⟨fun i => hy i (Set.mem_univ i), costl_nearB_mono hz hyz⟩
  have hBadR : (Bad.card : ℝ) * (1 / n) ^ 2 ≤
      (88 * (A + 7) + 1) * (q a h / q a lo) * (δ + 1 / n) := by
    have := hvol.trans hvol2
    rw [Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)] at this
    exact (ENNReal.ofReal_le_ofReal_iff (by
      have := cost_q_pos_real hb h; have := cost_q_pos_real hb lo; positivity)).1 this
  have hBad2 : (Bad.card : ℝ) ≤ (88 * (A + 7) + 1) * (q a h / q a lo) * (δ + 2 * Δ) / Δ ^ 2 := by
    have hq : 0 ≤ (88 * ((A : ℝ) + 7) + 1) * (q a h / q a lo) := by
      have := cost_q_pos_real hb h; have := cost_q_pos_real hb lo; positivity
    have hn2 : (n : ℝ) ^ 2 ≤ 1 / Δ ^ 2 := by
      rw [one_div, ← inv_pow]
      exact pow_le_pow_left₀ (by positivity) (by rw [← one_div]; exact hnle) 2
    have e : (Bad.card : ℝ) = (Bad.card : ℝ) * (1 / n) ^ 2 * (n : ℝ) ^ 2 := by
      field_simp
    rw [e]
    calc (Bad.card : ℝ) * (1 / n) ^ 2 * (n : ℝ) ^ 2
        ≤ (88 * (A + 7) + 1) * (q a h / q a lo) * (δ + 1 / n) * (1 / Δ ^ 2) :=
          mul_le_mul hBadR hn2 (by positivity) (by positivity)
      _ ≤ (88 * (A + 7) + 1) * (q a h / q a lo) * (δ + 2 * Δ) * (1 / Δ ^ 2) := by
          gcongr
      _ = _ := by ring
  have hsum : (((Icc 1 T).filter (fun t : ℕ => y₀ + (t : ℝ) • W ∈ S)).card : ℝ) ≤
      Bad.card * (K * T) := by
    have h12 : (((Icc 1 T).filter (fun t : ℕ => y₀ + (t : ℝ) • W ∈ S)).card : ℝ) ≤
        ∑ k ∈ Bad, (((Icc 1 T).filter (fun t => p t ∈ costlCube n k)).card : ℝ) := by
      exact_mod_cast h1.trans h2
    refine h12.trans ((sum_le_sum fun k _ => hk k).trans (le_of_eq ?_))
    rw [sum_const, nsmul_eq_mul]
  rw [div_le_iff₀ hT0]
  calc (((Icc 1 T).filter (fun t : ℕ => y₀ + (t : ℝ) • W ∈ S)).card : ℝ) ≤ Bad.card * (K * T) :=
        hsum
    _ ≤ ((88 * (A + 7) + 1) * (q a h / q a lo) * (δ + 2 * Δ) / Δ ^ 2) * (K * T) :=
        mul_le_mul_of_nonneg_right hBad2 (by positivity)
    _ = _ := by ring

end GelfondSarnak.PisotNumeration.COst
