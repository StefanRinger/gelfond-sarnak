import GelfondSarnak.LocalLaws.RankGridMeasure
import GelfondSarnak.LocalLaws.RankGridWindow

/-!
# Auxiliary lemmas for the smoothed digit readouts

Paper, `appendices/pisot-laws.tex`, Section `cllt:pisot-inner`, paragraphs "The rank
displacement" and "Grids and products".

* `rgReadF`, `rgBadF`: the reading of `c:window-reading` on the grid cells (divided by
  `a_* = ⌊β⌋`, "after division by `a_*`"), and the failed-cell indicator;
* `rgrid_point_bound`: at a point whose good cell reads the digit `d`,
  `|d − a_* G_K| ≤ a_*·1_bad + a_*|G − G_K|`;
* `rgrid_digit_system`: both digit systems are genuine greedy digits of a point `Y(v) ≥ 0` with
  `|Y(v) − v/c| ≤ C_Y` ("The word of `Y(v)` is genuinely greedy, and (c:rank-displacement)
  gives `|Y(v) − v/c| ≤ C`");
* `rgCoef`, `rgrid_trig`: the coefficients of `f = a_*·G_K`;
* `rgrid_lam_bounds`: the frequency `λ = ξ(k)β^{−ℓ}` of a mode `0 < ‖k‖ ≤ K₀'` at the inner
  height `ℓ = i + 2u` lies in the range of (cllt:pinnerphase), and the model coefficient bound
  `β^{−h}/(π|λ|) ≤ H^{−(96d+1)}`;
* `rgrid_err_le`: the error of (cllt:readout-error) with `B = 2dN`, `N ≤ 2H^{10}`,
  `K₀' ≈ H^{96}` and `η = H^{−(96d+1)}` is `O(H^{−1})`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open MeasureTheory UnitAddTorus GelfondSarnak.PisotNumeration GelfondSarnak.Pisot

/-! ### The grid reading and the failed-cell indicator -/

open Classical in
/-- The grid reading `min(last letter of read(g), a_*)/a_*` of a good cell, `0` on a bad cell. -/
def rgReadF {ι : Type} (N D : ℕ) (bad : Set (ι → Fin N)) (read : (ι → Fin N) → List ℕ) :
    (ι → Fin N) → ℂ :=
  fun g => if g ∈ bad then 0 else ((min ((read g).getLast?.getD 0) D : ℕ) : ℂ) / D

open Classical in
/-- The failed-cell indicator. -/
def rgBadF {ι : Type} (N : ℕ) (bad : Set (ι → Fin N)) : (ι → Fin N) → ℂ :=
  fun g => if g ∈ bad then 1 else 0

theorem rgReadF_norm_le {ι : Type} {N D : ℕ} (hD : 1 ≤ D) (bad : Set (ι → Fin N))
    (read : (ι → Fin N) → List ℕ) (g : ι → Fin N) : ‖rgReadF N D bad read g‖ ≤ 1 := by
  unfold rgReadF
  split_ifs
  · simp
  · rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]
    have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
    rw [div_le_one hD0]
    exact_mod_cast min_le_right _ _

theorem rgBadF_01 {ι : Type} {N : ℕ} (bad : Set (ι → Fin N)) (g : ι → Fin N) :
    rgBadF N bad g = 0 ∨ rgBadF N bad g = 1 := by
  unfold rgBadF
  split_ifs
  · right; rfl
  · left; rfl

/-- Paper, "Grids and products": the pointwise replacement error. -/
theorem rgrid_point_bound {ι : Type} {N : ℕ} (hN : 0 < N) {D : ℕ} (hD : 1 ≤ D)
    (bad : Set (ι → Fin N)) (read : (ι → Fin N) → List ℕ) (S : UnitAddTorus ι → ℂ)
    (q : UnitAddTorus ι) (dig : ℕ) (hdig : dig ≤ D)
    (hread : ∀ g, g ∉ bad → q ∈ ctorCell N g → (read g).getLast? = some dig) :
    ‖(dig : ℂ) - D * S q‖ ≤
      D * ‖rgGridFn N (rgBadF N bad) q‖ + D * ‖rgGridFn N (rgReadF N D bad read) q - S q‖ := by
  classical
  set g : ι → Fin N := fun i => ⟨rgIdx N q i, rgIdx_lt hN q i⟩ with hg
  have hq : q ∈ ctorCell N g := rgrid_mem_cell_idx hN q
  rw [rgGridFn_of_mem hN _ hq, rgGridFn_of_mem hN _ hq]
  have hD0 : (D : ℂ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
  have key : ‖(dig : ℂ) - D * rgReadF N D bad read g‖ ≤ D * ‖rgBadF N bad g‖ := by
    by_cases hb : g ∈ bad
    · simp only [rgReadF, rgBadF, if_pos hb, mul_zero, sub_zero, norm_one, mul_one,
        Complex.norm_natCast]
      exact_mod_cast hdig
    · have hl := hread g hb hq
      simp only [rgReadF, if_neg hb, hl, Option.getD_some, min_eq_left hdig]
      rw [mul_div_cancel₀ _ hD0, sub_self, norm_zero]
      positivity
  calc ‖(dig : ℂ) - D * S q‖ =
        ‖((dig : ℂ) - D * rgReadF N D bad read g) + D * (rgReadF N D bad read g - S q)‖ := by
          congr 1; ring
    _ ≤ ‖(dig : ℂ) - D * rgReadF N D bad read g‖ + ‖(D : ℂ) * (rgReadF N D bad read g - S q)‖ :=
          norm_add_le _ _
    _ ≤ D * ‖rgBadF N bad g‖ + D * ‖rgReadF N D bad read g - S q‖ := by
          rw [norm_mul, Complex.norm_natCast]; linarith

/-! ### The two digit systems -/

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper: "The rank displacement": both digit systems read genuine greedy digits of a point
`Y(v) ≥ 0` within `C_Y` of `v/c`. -/
theorem rgrid_digit_system (hP : IsPisot β) {a : ℕ → ℕ → ℕ} {c : ℝ}
    (hsys : PlltDigitSystem β a c) :
    0 < c ∧ ∃ (Y : ℕ → ℝ) (CY : ℝ), 0 ≤ CY ∧ ∀ v : ℕ,
      0 ≤ Y v ∧ (∀ i, a v i = digitAt β (Y v) i) ∧ |Y v - (v : ℝ) / c| ≤ CY := by
  have hβ : 1 < β := hP.2.1
  rcases hsys with ⟨rfl, rfl⟩ | ⟨m, c', hm, hc', htr, rfl, rfl⟩
  · refine ⟨one_pos, fun v => (v : ℝ), 0, le_rfl, fun v => ⟨Nat.cast_nonneg _, fun i => rfl, ?_⟩⟩
    simp
  · obtain ⟨Cd, hCd, hdisp⟩ := rgrid_rank_disp hP hm c' hc' htr
    refine ⟨hc', fun v => hornerR β (crankObjOf β m v).1, Cd / (c' : ℝ),
      div_nonneg hCd hc'.le, fun v => ⟨hornerR_nonneg (by linarith) _,
        fun i => rgrid_rank_digit hβ hm v i, hdisp v⟩⟩

/-! ### The coefficients of `f = a_*·G_K` -/

theorem rgrid_box_mono {ι : Type} [Fintype ι] [DecidableEq ι] {K K' : ℕ} (h : K ≤ K') :
    torusBox (ι := ι) K ⊆ torusBox K' := by
  intro k hk
  simp only [torusBox, Fintype.mem_piFinset, Finset.mem_Icc] at hk ⊢
  intro i
  obtain ⟨h1, h2⟩ := hk i
  constructor <;> omega

/-- The coefficients `a_*·w_K(k)·Ĝ(k)` on the box `‖k‖_∞ ≤ K`, zero outside. -/
def rgCoef (β : ℝ) [Fact (IsIntegral ℤ β)] (D K : ℕ) (G : CTorV β → ℂ) :
    (Fin (dimP β) → ℤ) → ℂ :=
  fun k => if k ∈ torusBox K then (D : ℂ) * ((fejerWeight K k : ℂ) * mFourierCoeff G k) else 0

theorem rgrid_trig (D : ℕ) {K K'' : ℕ} (hKK : K ≤ K'') (G Gs : CTorV β → ℂ)
    (hform : ∀ x, Gs x = ∑ k ∈ torusBox K,
      ((fejerWeight K k : ℂ) * mFourierCoeff G k) * mFourier k x) :
    (∀ q, trigEval β K'' (rgCoef β D K G) q = D * Gs q) ∧
      ∑ k ∈ torusBox K'', ‖rgCoef β D K G k‖ =
        D * ∑ k ∈ torusBox K, ‖(fejerWeight K k : ℂ) * mFourierCoeff G k‖ := by
  constructor
  · intro q
    unfold trigEval
    rw [← Finset.sum_subset (rgrid_box_mono hKK) (fun k _ hk => by simp [rgCoef, hk]), hform,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [rgCoef, if_pos hk]
    ring
  · rw [← Finset.sum_subset (rgrid_box_mono hKK) (fun k _ hk => by simp [rgCoef, hk]),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [rgCoef, if_pos hk, norm_mul, Complex.norm_natCast]

/-! ### The frequency range and the model coefficients -/

theorem rgrid_lam_bounds (hβ : 1 < β) {d u w h i K : ℕ} (hd : 1 ≤ d) {C₁ c lc a : ℝ}
    (hC₁ : 1 ≤ C₁) (hc : 0 < c) (hlc : 0 < lc)
    (hwi : w ≤ i) (hih : i + w < h) (hwu : (192 * d + 4) * u ≤ w)
    (hK2 : (K : ℝ) ≤ 2 * (β ^ u) ^ 96)
    (hup : |a| ≤ C₁ * K * (β ^ (i + 2 * u))⁻¹)
    (hlo : (β ^ (i + 2 * u))⁻¹ ≤ C₁ * (K : ℝ) ^ (d - 1) * |a|)
    (hH1 : C₁ * 2 ^ (d - 1) * c ≤ β ^ u * lc) (hH2 : 2 * C₁ * lc ≤ β ^ u * c)
    (hH3 : C₁ * 2 ^ (d - 1) ≤ β ^ u) :
    (β ^ h)⁻¹ * β ^ w * ((β ^ u) ^ (96 * d + 3))⁻¹ ≤ |-(a / c) * lc| ∧
      |-(a / c) * lc| ≤ (β ^ w)⁻¹ * (β ^ u) ^ (96 * d + 3) ∧
      (β ^ h)⁻¹ * (1 / (Real.pi * |a|)) ≤ ((β ^ u) ^ (96 * d + 1))⁻¹ := by
  have hβ0 : 0 < β := by linarith
  set H := β ^ u with hHdef
  have hH1' : 1 ≤ H := one_le_pow₀ hβ.le
  have hH0 : 0 < H := by linarith
  set ℓ := i + 2 * u with hℓ
  have hbℓ : 0 < β ^ ℓ := pow_pos hβ0 _
  have hbw : 0 < β ^ w := pow_pos hβ0 _
  have hbh : 0 < β ^ h := pow_pos hβ0 _
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hkd0 : (0 : ℝ) ≤ (K : ℝ) ^ (d - 1) := by positivity
  have ha0 : 0 < |a| := by
    by_contra hcon
    have : |a| = 0 := le_antisymm (not_lt.mp hcon) (abs_nonneg _)
    rw [this, mul_zero] at hlo
    have := inv_pos.mpr hbℓ
    linarith
  have habs : |-(a / c) * lc| = |a| * lc / c := by
    rw [abs_mul, abs_neg, abs_div, abs_of_pos hc, abs_of_pos hlc]; ring
  have hkd : (K : ℝ) ^ (d - 1) ≤ 2 ^ (d - 1) * H ^ (96 * (d - 1)) := by
    calc (K : ℝ) ^ (d - 1) ≤ (2 * H ^ 96) ^ (d - 1) := pow_le_pow_left₀ hK0 hK2 _
      _ = 2 ^ (d - 1) * H ^ (96 * (d - 1)) := by rw [mul_pow, ← pow_mul]
  have hEbig : β ^ ℓ * β ^ w ≤ β ^ h * H ^ 2 := by
    rw [hHdef, ← pow_mul, ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ hβ.le (by omega)
  have hEw : (β ^ ℓ)⁻¹ ≤ (β ^ w)⁻¹ := inv_anti₀ hbw (pow_le_pow_right₀ hβ.le (by omega))
  have hHw : H ^ (192 * d + 4) ≤ β ^ w := by
    rw [hHdef, ← pow_mul]
    exact pow_le_pow_right₀ hβ.le (by nlinarith)
  refine ⟨?_, ?_, ?_⟩
  · -- the lower end of the range
    rw [habs, mul_inv_le_iff₀ (pow_pos hH0 _), div_mul_eq_mul_div, le_div_iff₀ hc]
    have hZ : (β ^ h)⁻¹ * β ^ w ≤ H ^ 2 * (β ^ ℓ)⁻¹ := by
      rw [inv_mul_le_iff₀ hbh, show β ^ h * (H ^ 2 * (β ^ ℓ)⁻¹) = (β ^ h * H ^ 2) / β ^ ℓ by
        field_simp, le_div_iff₀ hbℓ]
      linarith
    have f2 : H ^ 2 * (β ^ ℓ)⁻¹ ≤ H ^ 2 * (C₁ * (K : ℝ) ^ (d - 1) * |a|) :=
      mul_le_mul_of_nonneg_left hlo (by positivity)
    have f4 : H ^ 2 * (C₁ * (K : ℝ) ^ (d - 1) * |a|) ≤
        H ^ 2 * (C₁ * (2 ^ (d - 1) * H ^ (96 * (d - 1))) * |a|) := by
      gcongr
    have f45 := mul_le_mul_of_nonneg_right (hZ.trans (f2.trans f4)) hc.le
    have f5 : H ^ 2 * (C₁ * (2 ^ (d - 1) * H ^ (96 * (d - 1))) * |a|) * c =
        (C₁ * 2 ^ (d - 1) * c) * (H ^ 2 * H ^ (96 * (d - 1)) * |a|) := by ring
    have f6 : (C₁ * 2 ^ (d - 1) * c) * (H ^ 2 * H ^ (96 * (d - 1)) * |a|) ≤
        (H * lc) * (H ^ 2 * H ^ (96 * (d - 1)) * |a|) :=
      mul_le_mul_of_nonneg_right hH1 (by positivity)
    have f7 : H * lc * (H ^ 2 * H ^ (96 * (d - 1)) * |a|) =
        H ^ (96 * (d - 1) + 3) * (|a| * lc) := by ring
    have f8 : H ^ (96 * (d - 1) + 3) ≤ H ^ (96 * d + 3) := pow_le_pow_right₀ hH1' (by omega)
    have f9 := mul_le_mul_of_nonneg_right f8 (by positivity : (0 : ℝ) ≤ |a| * lc)
    nlinarith
  · -- the upper end of the range
    rw [habs, div_le_iff₀ hc]
    have h_a : |a| ≤ C₁ * (2 * H ^ 96) * (β ^ w)⁻¹ := by
      calc |a| ≤ C₁ * K * (β ^ ℓ)⁻¹ := hup
        _ ≤ C₁ * (2 * H ^ 96) * (β ^ w)⁻¹ := by gcongr
    have e1 := mul_le_mul_of_nonneg_right h_a hlc.le
    have e2 : C₁ * (2 * H ^ 96) * (β ^ w)⁻¹ * lc = (2 * C₁ * lc) * (H ^ 96 * (β ^ w)⁻¹) := by
      ring
    have e3 : (2 * C₁ * lc) * (H ^ 96 * (β ^ w)⁻¹) ≤ (H * c) * (H ^ 96 * (β ^ w)⁻¹) :=
      mul_le_mul_of_nonneg_right hH2 (by positivity)
    have e4 : H * c * (H ^ 96 * (β ^ w)⁻¹) = c * (H ^ 97 * (β ^ w)⁻¹) := by ring
    have e5 : H ^ 97 ≤ H ^ (96 * d + 3) := pow_le_pow_right₀ hH1' (by omega)
    have e6 : c * (H ^ 97 * (β ^ w)⁻¹) ≤ c * (H ^ (96 * d + 3) * (β ^ w)⁻¹) := by gcongr
    nlinarith
  · -- the model coefficients
    have g1 : 1 / (Real.pi * |a|) ≤ 1 / |a| :=
      one_div_le_one_div_of_le ha0 (le_mul_of_one_le_left ha0.le
        (by linarith [Real.pi_gt_three]))
    have g2 : 1 / |a| ≤ C₁ * (K : ℝ) ^ (d - 1) * β ^ ℓ := by
      rw [div_le_iff₀ ha0]
      have := mul_le_mul_of_nonneg_right hlo hbℓ.le
      rw [inv_mul_cancel₀ hbℓ.ne'] at this
      nlinarith
    have g3 : (β ^ h)⁻¹ * β ^ ℓ ≤ H ^ 2 * (β ^ w)⁻¹ := by
      rw [inv_mul_le_iff₀ hbh, show β ^ h * (H ^ 2 * (β ^ w)⁻¹) = (β ^ h * H ^ 2) / β ^ w by
        field_simp, le_div_iff₀ hbw]
      linarith
    have g4 : (β ^ h)⁻¹ * (1 / (Real.pi * |a|)) ≤
        C₁ * (K : ℝ) ^ (d - 1) * ((β ^ h)⁻¹ * β ^ ℓ) := by
      have := mul_le_mul_of_nonneg_left (g1.trans g2) (inv_pos.mpr hbh).le
      linarith
    have g5 : C₁ * (K : ℝ) ^ (d - 1) * ((β ^ h)⁻¹ * β ^ ℓ) ≤
        C₁ * (2 ^ (d - 1) * H ^ (96 * (d - 1))) * (H ^ 2 * (β ^ w)⁻¹) := by
      gcongr
    have g6 : C₁ * (2 ^ (d - 1) * H ^ (96 * (d - 1))) * (H ^ 2 * (β ^ w)⁻¹) =
        (C₁ * 2 ^ (d - 1)) * (H ^ (96 * (d - 1) + 2) * (β ^ w)⁻¹) := by ring
    have g7 : (C₁ * 2 ^ (d - 1)) * (H ^ (96 * (d - 1) + 2) * (β ^ w)⁻¹) ≤
        H * (H ^ (96 * (d - 1) + 2) * (β ^ w)⁻¹) :=
      mul_le_mul_of_nonneg_right hH3 (by positivity)
    have g8 : H * (H ^ (96 * (d - 1) + 2) * (β ^ w)⁻¹) =
        H ^ (96 * (d - 1) + 3) * (β ^ w)⁻¹ := by ring
    have hexp : 192 * d + 4 = (96 * (d - 1) + 3) + (96 * d + 1) + 96 := by omega
    have g9 : (β ^ w)⁻¹ ≤ (H ^ (192 * d + 4))⁻¹ := inv_anti₀ (by positivity) hHw
    have g10 : H ^ (96 * (d - 1) + 3) * (β ^ w)⁻¹ ≤
        H ^ (96 * (d - 1) + 3) * (H ^ (192 * d + 4))⁻¹ :=
      mul_le_mul_of_nonneg_left g9 (by positivity)
    have g11 : H ^ (96 * (d - 1) + 3) * (H ^ (192 * d + 4))⁻¹ =
        (H ^ (96 * d + 1) * H ^ 96)⁻¹ := by
      have e : H ^ (192 * d + 4) = H ^ (96 * (d - 1) + 3) * (H ^ (96 * d + 1) * H ^ 96) := by
        rw [hexp, pow_add, pow_add, mul_assoc]
      have h1 : H ^ (96 * (d - 1) + 3) ≠ 0 := by positivity
      rw [e, mul_inv (H ^ (96 * (d - 1) + 3)), ← mul_assoc, mul_inv_cancel₀ h1, one_mul]
    have g12 : (H ^ (96 * d + 1) * H ^ 96)⁻¹ ≤ (H ^ (96 * d + 1))⁻¹ :=
      inv_anti₀ (by positivity) (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hH1'))
    linarith

/-! ### The error of (cllt:readout-error) -/

theorem rgrid_err_le {H : ℝ} (hH : 1 ≤ H) {d N K : ℕ} (hN : (N : ℝ) ≤ 2 * H ^ 10)
    (hK1 : H ^ 96 ≤ K) (hK2 : (K : ℝ) ≤ 2 * H ^ 96) {Cs : ℝ} (hCs : 0 ≤ Cs) :
    2 * (Cs * (2 * d * N * (K : ℝ) ^ (-(1 / 8 : ℝ)) + (K : ℝ) ^ d * (H ^ (96 * d + 1))⁻¹)) ≤
      2 * Cs * (4 * d + 2 ^ d) * H⁻¹ := by
  have hH0 : 0 < H := by linarith
  have hH96 : 0 < H ^ 96 := pow_pos hH0 _
  have hK0 : (0 : ℝ) < K := lt_of_lt_of_le hH96 hK1
  have t1 : (K : ℝ) ^ (-(1 / 8 : ℝ)) ≤ (H ^ 12)⁻¹ := by
    have h1 : (K : ℝ) ^ (-(1 / 8 : ℝ)) ≤ (H ^ 96) ^ (-(1 / 8 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hH96 hK1 (by norm_num)
    have h2 : (H ^ 96) ^ (-(1 / 8 : ℝ)) = (H ^ 12)⁻¹ := by
      rw [← Real.rpow_natCast H 96, ← Real.rpow_mul hH0.le, ← Real.rpow_natCast H 12,
        ← Real.rpow_neg hH0.le]
      norm_num
    linarith
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have t2 : 2 * (d : ℝ) * N * (K : ℝ) ^ (-(1 / 8 : ℝ)) ≤ 4 * d * H⁻¹ := by
    have h1 : 2 * (d : ℝ) * N * (K : ℝ) ^ (-(1 / 8 : ℝ)) ≤ 2 * d * (2 * H ^ 10) * (H ^ 12)⁻¹ := by
      gcongr
    have h2 : 2 * (d : ℝ) * (2 * H ^ 10) * (H ^ 12)⁻¹ = 4 * d * (H ^ 2)⁻¹ := by
      field_simp; ring
    have h3 : (H ^ 2)⁻¹ ≤ H⁻¹ := inv_anti₀ hH0 (by nlinarith)
    have h4 : 4 * (d : ℝ) * (H ^ 2)⁻¹ ≤ 4 * d * H⁻¹ := by gcongr
    linarith
  have t3 : (K : ℝ) ^ d * (H ^ (96 * d + 1))⁻¹ ≤ 2 ^ d * H⁻¹ := by
    have h1 : (K : ℝ) ^ d ≤ (2 * H ^ 96) ^ d := pow_le_pow_left₀ hK0.le hK2 _
    have h2 : (K : ℝ) ^ d * (H ^ (96 * d + 1))⁻¹ ≤ (2 * H ^ 96) ^ d * (H ^ (96 * d + 1))⁻¹ :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : (2 * H ^ 96) ^ d * (H ^ (96 * d + 1))⁻¹ = 2 ^ d * H⁻¹ := by
      rw [mul_pow, ← pow_mul, pow_succ]
      field_simp
    linarith
  have := add_le_add t2 t3
  have h5 : 2 * (Cs * (2 * d * N * (K : ℝ) ^ (-(1 / 8 : ℝ)) + (K : ℝ) ^ d * (H ^ (96 * d + 1))⁻¹))
      ≤ 2 * (Cs * (4 * d * H⁻¹ + 2 ^ d * H⁻¹)) := by gcongr
  linarith

end GelfondSarnak.LocalLaws
