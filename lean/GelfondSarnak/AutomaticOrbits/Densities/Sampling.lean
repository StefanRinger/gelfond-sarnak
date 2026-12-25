import GelfondSarnak.AutomaticOrbits.Densities.CellMeans
import GelfondSarnak.AutomaticOrbits.Densities.WeightedMeans
import Mathlib.Data.Nat.Count
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Regular samplings of the natural numbers

For `cor:adm-densities`. A sequence `y 0 ≤ y 1 ≤ …` of natural numbers is a regular sampling of
index `γ > 0` if it is equidistributed modulo every integer and its counting function
`Q b = #{n : y n < b}` satisfies `Q b / Q Y - (b / Y) ^ γ → 0`, uniformly in `b ≤ Y`, as `Y → ∞`.
The three inputs of the corollary are of this kind: `n` with `γ = 1`, and `⌊λ n ^ c⌋`,
`⌊λ p_n ^ c⌋` with `γ = 1 / c`.

The file contains the definition, its first consequences, and the masses that such a sequence
gives to progressions, for the counting weights and for the weights `1 / (n + 1)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits.Densities

open Classical Filter Topology Finset
open scoped BigOperators

/-- A regular sampling `y` of index `γ`, with counting function `Q b = #{n : y n < b}`. -/
structure IsRegularSampling (y Q : ℕ → ℕ) (γ : ℝ) : Prop where
  /-- `Q` counts the indices with `y n < b`; in particular `y` is nondecreasing. -/
  lt_iff : ∀ n b, y n < b ↔ n < Q b
  /-- Equidistribution modulo every fixed integer. -/
  equidistributed : ∀ M : ℕ, 0 < M → ∀ ρ < M,
    Tendsto (fun N : ℕ => (((range N).filter fun n => y n % M = ρ).card : ℝ) / N) atTop
      (𝓝 (1 / (M : ℝ)))
  /-- Regular variation of the counting function, uniformly on `[0, Y]`. -/
  growth : ∀ η : ℝ, 0 < η → ∀ᶠ Y : ℕ in atTop, ∀ b ≤ Y,
    |(Q b : ℝ) / Q Y - ((b : ℝ) / Y) ^ γ| ≤ η

namespace IsRegularSampling

variable {y Q : ℕ → ℕ} {γ : ℝ} (h : IsRegularSampling y Q γ)
include h

theorem monotone_count : Monotone Q := by
  intro a b hab
  by_contra hlt
  push Not at hlt
  have h1 := (h.lt_iff (Q b) a).mpr hlt
  exact lt_irrefl _ ((h.lt_iff (Q b) b).mp (h1.trans_le hab))

theorem count_le (n : ℕ) : Q (y n) ≤ n := by
  by_contra hlt
  push Not at hlt
  exact lt_irrefl _ ((h.lt_iff n (y n)).mpr hlt)

theorem lt_count_succ (n : ℕ) : n < Q (y n + 1) := (h.lt_iff n _).mp (Nat.lt_succ_self _)

theorem tendsto_count : Tendsto Q atTop atTop :=
  tendsto_atTop.mpr fun n => (eventually_ge_atTop (y n + 1)).mono fun _ hb =>
    (h.lt_count_succ n).le.trans (h.monotone_count hb)

theorem tendsto_value : Tendsto y atTop atTop :=
  tendsto_atTop.mpr fun b => (eventually_ge_atTop (Q b)).mono fun n hn => by
    by_contra hlt
    push Not at hlt
    exact absurd ((h.lt_iff n b).mp hlt) (not_lt.mpr hn)

/-- Equidistribution with a linear error, for all initial segments. -/
theorem residue_count_bound {M : ℕ} (hM : 0 < M) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ < M, ∀ N : ℕ,
      |(((range N).filter fun n => y n % M = ρ).card : ℝ) - N / M| ≤ η * N + C := by
  have h1 : ∀ ρ ∈ range M, ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      |(((range N).filter fun n => y n % M = ρ).card : ℝ) - N / M| ≤ η * N + C := by
    intro ρ hρ
    refine exists_affine_bound (F := fun N : ℕ => (N : ℝ))
      (S := fun N : ℕ => (((range N).filter fun n => y n % M = ρ).card : ℝ) - N / M)
      (fun N => Nat.cast_nonneg N) (fun N hN => ?_) ?_ hη
    · have : N = 0 := by exact_mod_cast hN
      subst this; simp
    · have h2 := (h.equidistributed M hM ρ (mem_range.mp hρ)).sub_const (1 / (M : ℝ))
      rw [sub_self] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNr : (0 : ℝ) < N := by exact_mod_cast hN
      have hMr : (0 : ℝ) < M := by exact_mod_cast hM
      field_simp
  choose! C hC hbound using h1
  refine ⟨∑ ρ ∈ range M, C ρ, sum_nonneg fun ρ hρ => hC ρ hρ, fun ρ hρ N => ?_⟩
  have h3 := hbound ρ (mem_range.mpr hρ) N
  have h4 : C ρ ≤ ∑ ρ ∈ range M, C ρ :=
    single_le_sum (f := C) (fun ρ hρ => hC ρ hρ) (mem_range.mpr hρ)
  linarith

/-- The counting function at consecutive integers is asymptotically constant. -/
theorem count_succ_ratio (hγ : 0 < γ) :
    Tendsto (fun Y : ℕ => (Q Y : ℝ) / Q (Y + 1)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun Y : ℕ => ((Y : ℝ) / ((Y + 1 : ℕ) : ℝ)) ^ γ) atTop (𝓝 1) := by
    have h2 : Tendsto (fun Y : ℕ => (Y : ℝ) / ((Y + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_natCast_div_add_atTop (1 : ℝ)
    simpa using h2.rpow_const (p := γ) (Or.inr hγ.le)
  rw [Metric.tendsto_nhds] at h1 ⊢
  intro ε hε
  filter_upwards [h1 (ε / 2) (by positivity),
    (tendsto_add_atTop_nat 1).eventually (h.growth (ε / 2) (by positivity))] with Y h3 h4
  have h5 := h4 Y (Nat.le_succ Y)
  rw [Real.dist_eq] at h3 ⊢
  calc |(Q Y : ℝ) / Q (Y + 1) - 1| =
        |((Q Y : ℝ) / Q (Y + 1) - ((Y : ℝ) / ((Y + 1 : ℕ) : ℝ)) ^ γ) +
          (((Y : ℝ) / ((Y + 1 : ℕ) : ℝ)) ^ γ - 1)| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ < ε := by linarith

end IsRegularSampling

/-! ### The cell comparison for samplings -/

/-- `cell_sum_approx` for the weight that a sequence `y` carries from weighted indices `T` to its
values. -/
theorem cell_sum_approx_sampling {n M h : ℕ} (hM : 0 < M) (hh : 0 < h) (φ : ℕ → ℕ → ℝ)
    (E : Finset (ℕ × ℕ)) (hE : E ⊆ range n ×ˢ range M) (V : ℕ → ℝ)
    (hV : ∀ y, 0 ≤ V y ∧ V y ≤ 1) (hφ : ∀ β ρ, 0 ≤ φ β ρ ∧ φ β ρ ≤ 1)
    (hcell : ∀ y, y < n * h → (y / h, y % M) ∉ E → V y = φ (y / h) (y % M))
    (T : Finset ℕ) (y : ℕ → ℕ) (hy : ∀ i ∈ T, y i < n * h) (ω : ℕ → ℝ) (hω : ∀ i, 0 ≤ ω i)
    (H : ℕ → ℝ) (δ : ℝ)
    (hH : ∀ ρ < M, ∀ b ≤ n * h, |∑ i ∈ T with y i < b ∧ y i % M = ρ, ω i - H b / M| ≤ δ) :
    |∑ i ∈ T, ω i * V (y i) - cellSum n M h E φ H| ≤ 4 * (n * M) * δ + badSum M h E H := by
  set μ : ℕ → ℝ := fun j => ∑ i ∈ T with y i = j, ω i with hμ
  have h1 : ∑ j ∈ range (n * h), μ j * V j = ∑ i ∈ T, ω i * V (y i) := by
    rw [← sum_fiberwise_of_maps_to (t := range (n * h)) (g := y)
      (fun i hi => mem_range.mpr (hy i hi)) (fun i => ω i * V (y i))]
    refine sum_congr rfl fun j _ => ?_
    rw [hμ, sum_mul]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  have h2 : ∀ ρ b, ∑ j ∈ range b with j % M = ρ, μ j =
      ∑ i ∈ T with y i < b ∧ y i % M = ρ, ω i := by
    intro ρ b
    rw [← sum_fiberwise_of_maps_to (s := T.filter fun i => y i < b ∧ y i % M = ρ)
      (t := (range b).filter fun j => j % M = ρ) (g := y)
      (fun i hi => by
        obtain ⟨_, h3, h4⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨mem_range.mpr h3, h4⟩) ω]
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨h3, h4⟩ := mem_filter.mp hj
    rw [hμ, filter_filter]
    refine sum_congr (filter_congr fun i _ => ?_) fun _ _ => rfl
    constructor
    · rintro rfl; exact ⟨⟨mem_range.mp h3, h4⟩, rfl⟩
    · exact fun h5 => h5.2
  rw [← h1]
  exact cell_sum_approx hM hh φ E hE V hV hφ hcell μ (fun j => sum_nonneg fun i _ => hω i) H δ
    fun ρ hρ b hb => by rw [h2]; exact hH ρ hρ b hb

/-! ### Masses of progressions for the counting weights -/

/-- The increasing function `b ↦ (min b Y / Y) ^ γ` on the natural numbers. -/
def powerProfile (γ : ℝ) (Y b : ℕ) : ℝ := (((min b Y : ℕ) : ℝ) / Y) ^ γ

/-- The normalized counting weight of a regular sampling on `[0, Y)` gives every progression
modulo `M` in `[0, b)` the mass `(min b Y / Y) ^ γ / M` up to `o(1)`. -/
theorem IsRegularSampling.progression_mass {y Q : ℕ → ℕ} {γ : ℝ}
    (h : IsRegularSampling y Q γ) {M : ℕ} (hM : 0 < M) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ Y : ℕ in atTop, ∀ ρ < M, ∀ b : ℕ,
      |∑ _i ∈ range (Q Y) with y _i < b ∧ y _i % M = ρ, 1 / (Q Y : ℝ) -
        powerProfile γ Y b / M| ≤ δ := by
  obtain ⟨C, hC, hbound⟩ := h.residue_count_bound hM (η := δ / 4) (by positivity)
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  filter_upwards [h.growth (δ / 4) (by positivity),
    (tendsto_natCast_atTop_atTop.comp h.tendsto_count).eventually
      (eventually_ge_atTop (2 * C / δ)), h.tendsto_count.eventually (eventually_ge_atTop 1)]
    with Y hg hlarge hpos ρ hρ b
  have hQ : (0 : ℝ) < Q Y := by exact_mod_cast hpos
  set b' := min b Y with hb'
  have hmono := h.monotone_count (min_le_right b Y)
  have hset : (range (Q Y)).filter (fun i => y i < b ∧ y i % M = ρ) =
      (range (Q b')).filter fun i => y i % M = ρ := by
    ext i
    simp only [mem_filter, mem_range, ← h.lt_iff, hb', lt_min_iff]
    tauto
  rw [sum_const, hset, nsmul_eq_mul, mul_one_div]
  have h1 := hbound ρ hρ (Q b')
  have h2 := hg b' (min_le_right b Y)
  have h3 : (Q b' : ℝ) ≤ Q Y := by exact_mod_cast hmono
  have h4 : C ≤ δ / 2 * Q Y := by
    simp only [Function.comp_apply] at hlarge
    rw [div_le_iff₀ hδ] at hlarge; linarith
  have h5 : |(((range (Q b')).filter fun i => y i % M = ρ).card : ℝ) / Q Y -
      (Q b' : ℝ) / Q Y / M| ≤ 3 / 4 * δ := by
    rw [show (((range (Q b')).filter fun i => y i % M = ρ).card : ℝ) / Q Y -
      (Q b' : ℝ) / Q Y / M = ((((range (Q b')).filter fun i => y i % M = ρ).card : ℝ) -
        Q b' / M) / Q Y by field_simp, abs_div, abs_of_pos hQ, div_le_iff₀ hQ]
    have : δ / 4 * (Q b' : ℝ) ≤ δ / 4 * Q Y := mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith
  have h6 : |(Q b' : ℝ) / Q Y / M - powerProfile γ Y b / M| ≤ δ / 4 := by
    rw [← sub_div, abs_div, abs_of_pos (by linarith : (0 : ℝ) < M), div_le_iff₀ (by linarith)]
    have h7 : |(Q b' : ℝ) / Q Y - powerProfile γ Y b| ≤ δ / 4 := h2
    nlinarith
  calc _ = |((((range (Q b')).filter fun i => y i % M = ρ).card : ℝ) / Q Y -
        (Q b' : ℝ) / Q Y / M) + ((Q b' : ℝ) / Q Y / M - powerProfile γ Y b / M)| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ 3 / 4 * δ + δ / 4 := add_le_add h5 h6
    _ = δ := by ring

/-- Counting a residue class in an initial segment. -/
theorem abs_residue_count_sub_le {M : ℕ} (hM : 0 < M) {ρ : ℕ} (hρ : ρ < M) (N : ℕ) :
    |(((range N).filter fun n => n % M = ρ).card : ℝ) - N / M| ≤ 1 := by
  have h1 : ((range N).filter fun n => n % M = ρ).card =
      N / M + if ρ < N % M then 1 else 0 := by
    have h2 := Nat.count_modEq_card N hM ρ
    rw [Nat.count_eq_card_filter_range, Nat.mod_eq_of_lt hρ] at h2
    rw [← h2]
    congr 1
    ext n
    simp only [mem_filter, Nat.ModEq, Nat.mod_eq_of_lt hρ]
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have h3 : (N : ℝ) = M * (N / M : ℕ) + (N % M : ℕ) := by exact_mod_cast (Nat.div_add_mod N M).symm
  have h4 : ((N % M : ℕ) : ℝ) / M < 1 := by
    rw [div_lt_one hMr]; exact_mod_cast Nat.mod_lt N hM
  have h5 : 0 ≤ ((N % M : ℕ) : ℝ) / M := by positivity
  have h6 : (N : ℝ) / M = (N / M : ℕ) + ((N % M : ℕ) : ℝ) / M := by
    rw [div_eq_iff hMr.ne', add_mul, div_mul_cancel₀ _ hMr.ne']
    linarith
  rw [h1, h6, abs_le]
  push_cast
  split_ifs <;> constructor <;> linarith

/-- An antitone nonnegative weight is equidistributed over the residue classes up to its first
value. -/
theorem abs_antitone_progression_sub_le {w : ℕ → ℝ} (hw : Antitone w) (hw0 : ∀ n, 0 ≤ w n)
    {M : ℕ} (hM : 0 < M) {ρ : ℕ} (hρ : ρ < M) (N : ℕ) :
    |∑ n ∈ range N with n % M = ρ, w n - (∑ n ∈ range N, w n) / M| ≤ w 0 := by
  set s : ℕ → ℝ := fun n => (if n % M = ρ then 1 else 0) - 1 / (M : ℝ) with hs
  have hprefix : ∀ n, |∑ k ∈ range n, s k| ≤ 1 := by
    intro n
    have := abs_residue_count_sub_le hM hρ n
    rw [hs, sum_sub_distrib, sum_boole, sum_const, card_range, nsmul_eq_mul, mul_one_div]
    exact this
  have h1 : ∑ n ∈ range N with n % M = ρ, w n - (∑ n ∈ range N, w n) / M =
      ∑ n ∈ range N, s n * w n := by
    rw [sum_filter, sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    simp only [hs]
    by_cases hn : n % M = ρ
    · rw [ite_eq_left_iff.mpr fun h => absurd hn h, ite_eq_left_iff.mpr fun h => absurd hn h]; ring
    · rw [ite_eq_right_iff.mpr fun h => absurd h hn, ite_eq_right_iff.mpr fun h => absurd h hn]
      ring
  have hdiff : ∀ n, 0 ≤ w n - w (n + 1) := fun n => sub_nonneg.mpr (hw (Nat.le_succ n))
  rw [h1, summation_by_parts]
  calc _ ≤ |(∑ n ∈ range N, s n) * w N| +
        |∑ n ∈ range N, (∑ k ∈ range (n + 1), s k) * (w n - w (n + 1))| := abs_add_le _ _
    _ ≤ 1 * w N + ∑ n ∈ range N, 1 * (w n - w (n + 1)) := by
        refine add_le_add ?_ ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_))
        · rw [abs_mul, abs_of_nonneg (hw0 N)]
          exact mul_le_mul_of_nonneg_right (hprefix N) (hw0 N)
        · rw [abs_mul, abs_of_nonneg (hdiff n)]
          exact mul_le_mul_of_nonneg_right (hprefix (n + 1)) (hdiff n)
    _ = w 0 := by simp only [one_mul]; rw [sum_range_sub']; ring

/-- The weights `(j + 1) ^ γ - j ^ γ`, normalized on `[0, Y)`, give the progressions the same
limiting masses as a regular sampling of index `γ`. -/
theorem powerWeight_progression_mass {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) {M : ℕ} (hM : 0 < M)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ Y : ℕ in atTop, ∀ ρ < M, ∀ b : ℕ,
      |∑ i ∈ range Y with i < b ∧ i % M = ρ, powerWeight γ i / (Y : ℝ) ^ γ -
        powerProfile γ Y b / M| ≤ δ := by
  have htop : Tendsto (fun Y : ℕ => (Y : ℝ) ^ γ) atTop atTop :=
    (tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop
  filter_upwards [htop.eventually (eventually_ge_atTop (1 / δ)), eventually_ge_atTop 1]
    with Y hY hY1 ρ hρ b
  have hYr : (0 : ℝ) < Y := by exact_mod_cast hY1
  have hYγ : (0 : ℝ) < (Y : ℝ) ^ γ := Real.rpow_pos_of_pos hYr γ
  have hset : (range Y).filter (fun i => i < b ∧ i % M = ρ) =
      (range (min b Y)).filter fun i => i % M = ρ := by
    ext i
    simp only [mem_filter, mem_range, lt_min_iff]
    tauto
  have h1 := abs_antitone_progression_sub_le (powerWeight_antitone hγ hγ1)
    (fun n => (powerWeight_pos hγ n).le) hM hρ (min b Y)
  have h0 : powerWeight γ 0 = 1 := by simp [powerWeight, Real.zero_rpow hγ.ne']
  rw [sum_powerWeight hγ, h0] at h1
  rw [hset, ← sum_div]
  have h2 : powerProfile γ Y b / M = ((min b Y : ℕ) : ℝ) ^ γ / M / (Y : ℝ) ^ γ := by
    rw [powerProfile, Real.div_rpow (Nat.cast_nonneg _) hYr.le]; ring
  rw [h2, ← sub_div, abs_div, abs_of_pos hYγ, div_le_iff₀ hYγ]
  rw [div_le_iff₀ hδ] at hY
  linarith

end GelfondSarnak.AutomaticOrbits.Densities
