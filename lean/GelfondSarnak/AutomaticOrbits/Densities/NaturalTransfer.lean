import GelfondSarnak.AutomaticOrbits.Densities.Sampling

/-!
# Natural densities along regular samplings

For `cor:adm-densities` (ii), (iii). Let `V` take values in `[0, 1]` and be a function of the top
digits, the length class and a residue class in the sense of `DigitCellApproximable`. Along a
regular sampling `y` of index `γ ≤ 1` the means of `V (y n)` are asymptotic to the means of `V`
with the weights `(j + 1) ^ γ - j ^ γ` (`natural_comparison`). Hence the means of `V (y n)` converge
exactly when the ordinary means of `V` do, with the same limit (`natural_transfer`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits.Densities

open Classical Filter Topology Finset
open scoped BigOperators

theorem powerProfile_mono {γ : ℝ} (hγ : 0 < γ) (Y : ℕ) : Monotone (powerProfile γ Y) := by
  intro a b hab
  unfold powerProfile
  refine Real.rpow_le_rpow (by positivity) ?_ hγ.le
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg Y)
  exact_mod_cast min_le_min_right Y hab

/-- The increment of the profile over the cylinder with index `β ≥ 1` is at most `1 / β`. -/
theorem powerProfile_increment_le {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) {Y β h : ℕ} (hY : 0 < Y)
    (hβ : 0 < β) :
    powerProfile γ Y ((β + 1) * h) - powerProfile γ Y (β * h) ≤ 1 / β := by
  have hYr : (0 : ℝ) < Y := by exact_mod_cast hY
  have hβr : (0 : ℝ) < β := by exact_mod_cast hβ
  unfold powerProfile
  by_cases hle : Y ≤ β * h
  · have h1 : Y ≤ (β + 1) * h := hle.trans (Nat.mul_le_mul_right h (Nat.le_succ β))
    rw [min_eq_right hle, min_eq_right h1, sub_self]
    positivity
  · push Not at hle
    rw [min_eq_left hle.le]
    set x : ℝ := ((β * h : ℕ) : ℝ) / Y with hx
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ 1 := by
      rw [hx, div_le_one hYr]; exact_mod_cast hle.le
    have hu : 1 ≤ 1 + 1 / (β : ℝ) := by
      have : 0 < 1 / (β : ℝ) := by positivity
      linarith
    have h1 : ((min ((β + 1) * h) Y : ℕ) : ℝ) / Y ≤ x * (1 + 1 / β) := by
      have h2 : ((min ((β + 1) * h) Y : ℕ) : ℝ) ≤ (((β + 1) * h : ℕ) : ℝ) := by
        exact_mod_cast min_le_left _ _
      calc _ ≤ (((β + 1) * h : ℕ) : ℝ) / Y := div_le_div_of_nonneg_right h2 hYr.le
        _ = x * (1 + 1 / β) := by rw [hx]; push_cast; field_simp
    have h3 : (((min ((β + 1) * h) Y : ℕ) : ℝ) / Y) ^ γ ≤ x ^ γ * (1 + 1 / β) := by
      calc _ ≤ (x * (1 + 1 / β)) ^ γ := Real.rpow_le_rpow (by positivity) h1 hγ.le
        _ = x ^ γ * (1 + 1 / β) ^ γ := Real.mul_rpow hx0 (by positivity)
        _ ≤ x ^ γ * (1 + 1 / β) ^ (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hu hγ1)
              (Real.rpow_nonneg hx0 γ)
        _ = _ := by rw [Real.rpow_one]
    have h4 : x ^ γ ≤ 1 := Real.rpow_le_one hx0 hx1 hγ.le
    have h5 : 0 < 1 / (β : ℝ) := by positivity
    nlinarith

/-- The mass of the exceptional cells for the counting weights: with a proportion `t ^ 2` of
exceptional cells it is at most `(2 a t) ^ γ + t`. -/
theorem badSum_powerProfile_le {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) {n M h Y : ℕ} {a t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (hM : 0 < M) (hY : 0 < Y) (E : Finset (ℕ × ℕ))
    (hE : E ⊆ range n ×ˢ range M) (hcard : (E.card : ℝ) ≤ t ^ 2 * (n * M))
    (hn : 1 ≤ t ^ 2 * n) (hwidth : ((n * h : ℕ) : ℝ) ≤ a * Y) :
    badSum M h E (powerProfile γ Y) ≤ (2 * a * t) ^ γ + t := by
  have hYr : (0 : ℝ) < Y := by exact_mod_cast hY
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hnr : (0 : ℝ) < n := by
    by_contra hneg
    have : (n : ℝ) = 0 := le_antisymm (not_lt.mp hneg) (Nat.cast_nonneg n)
    rw [this] at hn; linarith
  have htn : 1 ≤ t * n := by
    have : t ^ 2 * n ≤ t * n := by
      apply mul_le_mul_of_nonneg_right _ hnr.le; nlinarith
    linarith
  set k := ⌈t * n⌉₊ with hk
  have hk1 : t * n ≤ k := Nat.le_ceil _
  have hk2 : (k : ℝ) ≤ 2 * (t * n) := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ t * (n : ℝ))).le
    linarith
  set g : ℕ → ℝ := fun β => powerProfile γ Y ((β + 1) * h) - powerProfile γ Y (β * h) with hg
  have hg0 : ∀ β, 0 ≤ g β := fun β =>
    sub_nonneg.mpr (powerProfile_mono hγ Y (Nat.mul_le_mul_right h (Nat.le_succ β)))
  have hterm : ∀ x ∈ E, g x.1 / M ≤
      (if x.1 < k then g x.1 / M else 0) + 1 / (t * n) / M := by
    intro x _
    split_ifs with hx
    · have : 0 ≤ 1 / (t * n) / (M : ℝ) := by positivity
      linarith
    · push Not at hx
      have hxr : t * n ≤ x.1 := hk1.trans (by exact_mod_cast hx)
      have hxpos : 0 < x.1 := by
        have : (0 : ℝ) < x.1 := by linarith
        exact_mod_cast this
      rw [zero_add]
      refine div_le_div_of_nonneg_right ?_ hMr.le
      exact (powerProfile_increment_le hγ hγ1 hY hxpos).trans
        (div_le_div_of_nonneg_left zero_le_one (by positivity) hxr)
  have hfirst : ∑ x ∈ E, (if x.1 < k then g x.1 / M else 0) ≤ (2 * a * t) ^ γ := by
    have h1 : ∑ x ∈ E, (if x.1 < k then g x.1 / (M : ℝ) else 0) ≤
        ∑ x ∈ range k ×ˢ range M, g x.1 / (M : ℝ) := by
      rw [← sum_filter]
      refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_)
        fun x _ _ => div_nonneg (hg0 _) hMr.le
      obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
      exact mem_product.mpr ⟨mem_range.mpr hx2, (mem_product.mp (hE hx1)).2⟩
    have h2 : ∑ x ∈ range k ×ˢ range M, g x.1 / (M : ℝ) = powerProfile γ Y (k * h) := by
      rw [sum_product]
      have h3 : ∀ β ∈ range k, ∑ _ρ ∈ range M, g β / (M : ℝ) = g β := by
        intro β _
        rw [sum_const, card_range, nsmul_eq_mul]; field_simp
      rw [sum_congr rfl h3, hg, sum_range_sub (fun β => powerProfile γ Y (β * h))]
      simp [powerProfile, Real.zero_rpow hγ.ne']
    refine h1.trans (h2.trans_le ?_)
    unfold powerProfile
    refine Real.rpow_le_rpow (by positivity) ?_ hγ.le
    rw [div_le_iff₀ hYr]
    calc ((min (k * h) Y : ℕ) : ℝ) ≤ ((k * h : ℕ) : ℝ) := by exact_mod_cast min_le_left _ _
      _ = k * h := by push_cast; ring
      _ ≤ 2 * (t * n) * h := mul_le_mul_of_nonneg_right hk2 (Nat.cast_nonneg h)
      _ = 2 * t * ((n * h : ℕ) : ℝ) := by push_cast; ring
      _ ≤ 2 * t * (a * Y) := mul_le_mul_of_nonneg_left hwidth (by positivity)
      _ = 2 * a * t * Y := by ring
  have hsecond : (E.card : ℝ) * (1 / (t * n) / M) ≤ t := by
    calc (E.card : ℝ) * (1 / (t * n) / M) ≤ t ^ 2 * (n * M) * (1 / (t * n) / M) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = t := by field_simp
  calc badSum M h E (powerProfile γ Y) = ∑ x ∈ E, g x.1 / M := rfl
    _ ≤ ∑ x ∈ E, ((if x.1 < k then g x.1 / M else 0) + 1 / (t * n) / M) := sum_le_sum hterm
    _ = ∑ x ∈ E, (if x.1 < k then g x.1 / M else 0) + E.card * (1 / (t * n) / M) := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    _ ≤ _ := add_le_add hfirst hsecond

/-- Natural means along a regular sampling of index `γ ≤ 1` are asymptotic to the means of the
sequence itself with the weights `(j + 1) ^ γ - j ^ γ`. -/
theorem natural_comparison {q D : ℕ} (hq : 2 ≤ q) {V : ℕ → ℝ} (hV : ∀ y, 0 ≤ V y ∧ V y ≤ 1)
    (hcells : DigitCellApproximable q D V) {y Q : ℕ → ℕ} {γ : ℝ} (hy : IsRegularSampling y Q γ)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    Tendsto (fun Y : ℕ => (∑ n ∈ range (Q Y), V (y n)) / (Q Y : ℝ) -
      (∑ j ∈ range Y, V j * powerWeight γ j) / (Y : ℝ) ^ γ) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have hqpos : 0 < q := by omega
  -- the proportion of exceptional cells
  obtain ⟨t, ht0, ht1, htη⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ (2 * (q : ℝ) * t) ^ γ + t < η / 4 := by
    have hlim : Tendsto (fun t : ℝ => (2 * (q : ℝ) * t) ^ γ + t) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℝ => (2 * (q : ℝ) * t) ^ γ + t) 0 := by
        refine ContinuousAt.add (ContinuousAt.rpow_const (by fun_prop) (Or.inr hγ.le))
          continuousAt_id
      have h0 : (2 * (q : ℝ) * 0) ^ γ + 0 = 0 := by rw [mul_zero, Real.zero_rpow hγ.ne', add_zero]
      have := hc.tendsto
      rw [h0] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨t, h1, h2, h3⟩ := ((hlim.eventually (gt_mem_nhds (by positivity : 0 < η / 4))).and
      ((Ioc_mem_nhdsGT (zero_lt_one' ℝ)) : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioc (0 : ℝ) 1)).exists
    exact ⟨t, h2, h3, h1⟩
  obtain ⟨B, M, W₀, φ, E, hM, hBW₀, -, hbig, hE, hcard, hφ, -, hval⟩ :=
    hcells (t ^ 2) (by positivity)
  have hqBr : (0 : ℝ) < (q : ℝ) ^ B := by positivity
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  set δ : ℝ := η / (32 * ((q : ℝ) ^ B * M)) with hδdef
  have hδ : 0 < δ := by positivity
  filter_upwards [hy.progression_mass hM hδ, powerWeight_progression_mass hγ hγ1 hM hδ,
    eventually_gt_atTop (q ^ W₀), eventually_ge_atTop 2] with Y hm1 hm2 hYW hY2
  have hY0 : 0 < Y := by omega
  set W := Nat.clog q Y with hW
  have hYle : Y ≤ q ^ W := Nat.le_pow_clog (by omega) Y
  have hWW₀ : W₀ ≤ W := by
    by_contra hlt
    push Not at hlt
    exact absurd (hYW.trans_le hYle) (not_lt.mpr (Nat.pow_le_pow_right hqpos hlt.le))
  have hBW : B ≤ W := hBW₀.trans hWW₀
  have hpowW : q ^ B * q ^ (W - B) = q ^ W := by rw [← pow_add, Nat.add_sub_of_le hBW]
  have hwidth : ((q ^ B * q ^ (W - B) : ℕ) : ℝ) ≤ (q : ℝ) * Y := by
    rw [hpowW]
    have h1 : q ^ W.pred < Y := Nat.pow_pred_clog_lt_self (by omega) (by omega)
    have h2 : 0 < W := Nat.clog_pos (by omega) hY2
    have h3 : q ^ W = q * q ^ W.pred := by
      rw [← pow_succ', ← Nat.succ_eq_add_one, Nat.succ_pred_eq_of_pos h2]
    rw [h3]
    exact_mod_cast Nat.mul_le_mul_left q h1.le
  have hcell : ∀ j, j < q ^ B * q ^ (W - B) → (j / q ^ (W - B), j % M) ∉ E →
      V j = φ W (j / q ^ (W - B)) (j % M) := by
    intro j hj hjE
    rw [hpowW] at hj
    exact hval W hWW₀ j hj hjE
  have hbad : badSum M (q ^ (W - B)) E (powerProfile γ Y) < η / 4 := by
    refine lt_of_le_of_lt (badSum_powerProfile_le hγ hγ1 (n := q ^ B) (a := q) ht0 ht1 hM hY0 E hE
      (by push_cast; exact hcard) (by push_cast; exact hbig) hwidth) htη
  have h1 := cell_sum_approx_sampling hM (pow_pos hqpos (W - B)) (φ W) E hE V hV (hφ W) hcell
    (range (Q Y)) y (fun i hi => by
      rw [hpowW]; exact ((hy.lt_iff i Y).mpr (mem_range.mp hi)).trans_le hYle)
    (fun _ => 1 / (Q Y : ℝ)) (fun _ => by positivity) (powerProfile γ Y) δ
    (fun ρ hρ b _ => hm1 ρ hρ b)
  have h2 := cell_sum_approx_sampling hM (pow_pos hqpos (W - B)) (φ W) E hE V hV (hφ W) hcell
    (range Y) (fun j => j) (fun i hi => by rw [hpowW]; exact (mem_range.mp hi).trans_le hYle)
    (fun j => powerWeight γ j / (Y : ℝ) ^ γ)
    (fun j => div_nonneg (powerWeight_pos hγ j).le (by positivity)) (powerProfile γ Y) δ
    (fun ρ hρ b _ => hm2 ρ hρ b)
  have h3 : ∑ i ∈ range (Q Y), 1 / (Q Y : ℝ) * V (y i) = (∑ n ∈ range (Q Y), V (y n)) / Q Y := by
    rw [← mul_sum]; ring
  have h4 : ∑ j ∈ range Y, powerWeight γ j / (Y : ℝ) ^ γ * V j =
      (∑ j ∈ range Y, V j * powerWeight γ j) / (Y : ℝ) ^ γ := by
    rw [sum_div]; exact sum_congr rfl fun j _ => by ring
  have h5 : 4 * (((q ^ B : ℕ) : ℝ) * M) * δ = η / 8 := by
    rw [hδdef]; push_cast; field_simp; ring
  rw [h3, h5] at h1
  rw [h4, h5] at h2
  rw [Real.dist_eq, sub_zero]
  rw [abs_le] at h1 h2
  rw [abs_lt]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The means of a bounded sequence along the indices `N` converge if and only if they converge
along the values `Q Y` of the counting function of a regular sampling. -/
theorem mean_tendsto_iff_along_count {y Q : ℕ → ℕ} {γ : ℝ} (hy : IsRegularSampling y Q γ)
    (hγ : 0 < γ) {u : ℕ → ℝ} (hu : ∀ n, |u n| ≤ 1) {d : ℝ} :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, u n) / (N : ℝ)) atTop (𝓝 d) ↔
      Tendsto (fun Y : ℕ => (∑ n ∈ range (Q Y), u n) / (Q Y : ℝ)) atTop (𝓝 d) := by
  constructor
  · intro h; exact h.comp hy.tendsto_count
  · intro h
    have h1 := h.comp hy.tendsto_value
    have h2 : Tendsto (fun N : ℕ => (∑ n ∈ range N, u n) / (N : ℝ) -
        (∑ n ∈ range (Q (y N)), u n) / (Q (y N) : ℝ)) atTop (𝓝 0) := by
      have hratio := (hy.count_succ_ratio hγ).comp hy.tendsto_value
      have hlim : Tendsto (fun N : ℕ => 2 * (1 - (Q (y N) : ℝ) / Q (y N + 1))) atTop (𝓝 0) := by
        simpa using (hratio.const_sub 1).const_mul 2
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [eventually_ge_atTop 1,
        (hy.tendsto_count.comp hy.tendsto_value).eventually (eventually_ge_atTop 1)] with N hN hQ1
      have hle := hy.count_le N
      have hlt := hy.lt_count_succ N
      simp only [Function.comp_apply] at hQ1
      have hNr : (0 : ℝ) < N := by exact_mod_cast hN
      have hQr : (0 : ℝ) < Q (y N) := by exact_mod_cast hQ1
      have hQ' : (N : ℝ) ≤ Q (y N + 1) := by exact_mod_cast hlt.le
      have hle' : (Q (y N) : ℝ) ≤ N := by exact_mod_cast hle
      have h3 : ∑ n ∈ range N, u n =
          ∑ n ∈ range (Q (y N)), u n + ∑ n ∈ Ico (Q (y N)) N, u n :=
        (sum_range_add_sum_Ico _ hle).symm
      have h4 : |∑ n ∈ range (Q (y N)), u n| ≤ Q (y N) := by
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun n _ => hu n).trans ?_)
        simp
      have h5 : |∑ n ∈ Ico (Q (y N)) N, u n| ≤ N - Q (y N) := by
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun n _ => hu n).trans ?_)
        rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub hle]
      set S := ∑ n ∈ range (Q (y N)), u n
      set R := ∑ n ∈ Ico (Q (y N)) N, u n
      set K : ℝ := ((Q (y N) : ℕ) : ℝ)
      have h6 : (S + R) / N - S / K = R / N - S / K * (1 - K / N) := by field_simp; ring
      have h7 : |S / K| ≤ 1 := by rw [abs_div, abs_of_pos hQr, div_le_one hQr]; exact h4
      have h8 : 0 ≤ 1 - K / N := by rw [sub_nonneg, div_le_one hNr]; exact hle'
      rw [Real.norm_eq_abs, h3, h6]
      calc _ ≤ |R / N| + |S / K * (1 - K / N)| := abs_sub _ _
        _ ≤ (1 - K / N) + 1 * (1 - K / N) := by
            refine add_le_add ?_ ?_
            · rw [abs_div, abs_of_pos hNr, div_le_iff₀ hNr, sub_mul, div_mul_cancel₀ _ hNr.ne',
                one_mul]
              exact h5
            · rw [abs_mul, abs_of_nonneg h8]
              exact mul_le_mul_of_nonneg_right h7 h8
        _ = 2 * (1 - K / N) := by ring
        _ ≤ 2 * (1 - K / Q (y N + 1)) := by
            have := div_le_div_of_nonneg_left hQr.le hNr hQ'
            linarith
    simpa using h2.add h1

/-- For `cor:adm-densities` (ii), (iii): along a regular sampling of index `γ ≤ 1` the means of `V`
converge if and only if the means of `V` over the initial segments converge, with the same
limit. -/
theorem natural_transfer {q D : ℕ} (hq : 2 ≤ q) {V : ℕ → ℝ} (hV : ∀ y, 0 ≤ V y ∧ V y ≤ 1)
    (hcells : DigitCellApproximable q D V) {y Q : ℕ → ℕ} {γ : ℝ} (hy : IsRegularSampling y Q γ)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (d : ℝ) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, V (y n)) / (N : ℝ)) atTop (𝓝 d) ↔
      Tendsto (fun N : ℕ => (∑ n ∈ range N, V n) / (N : ℝ)) atTop (𝓝 d) := by
  rw [mean_tendsto_iff_along_count hy hγ (fun n => abs_le.mpr ⟨by linarith [(hV (y n)).1],
    (hV (y n)).2⟩), mean_tendsto_iff_powerWeight_mean hγ hγ1]
  have h := natural_comparison hq hV hcells hy hγ hγ1
  constructor
  · intro h1; simpa using h1.sub h
  · intro h1; simpa using h.add h1

end GelfondSarnak.AutomaticOrbits.Densities
