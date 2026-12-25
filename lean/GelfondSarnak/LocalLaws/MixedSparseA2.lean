import GelfondSarnak.LocalLaws.MixedSparseA1

/-!
# Mixed laws: the lower bound for a nonzero partial sum

Paper, proof of Lemma `cllt:sparse`, paragraph "A bound for a nonzero partial sum"
(`appendices/pisot-laws.tex`). For modes with coefficients bounded by `D`,
heights in `[H_min, H_max]` and nonzero sum `V`, with `B' = H_max - H_min`,
`M = 3 n D e^{B'}`, `h₀ = ⌊H_max/log φ⌋`, `j₀ = ⌊H_max/log q⌋`:

* a single type or equal signs: `|V| ≥ e^{-H_max}/(2 φ² M)` (norm bound) or `|V| ≥ e^{-H_max}`;
* opposite signs: Baker's theorem (`BakerGoldenWeakStatement`) for
  `Λ = -(h₀+2) log φ + j₀ log q + log(-(X + Y φ)/Z)` and `|V| = |q^{-j₀} Z| |e^Λ - 1|`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset

theorem mixed_pow_le_exp_height {r H Hmin Hmax : ℝ} (hr : 0 < r) {k0 k : ℕ} (hk : k ≤ k0)
    (h0 : (k0 : ℝ) * Real.log r ≤ Hmax) (h1 : Hmin ≤ (k : ℝ) * Real.log r) :
    r ^ (k0 - k) ≤ Real.exp (Hmax - Hmin) := by
  rw [← Real.exp_log (pow_pos hr _), Real.log_pow, Nat.cast_sub hk]
  exact Real.exp_le_exp.2 (by nlinarith)

set_option maxHeartbeats 1000000 in
/-- Paper: eq. `cllt:jointbaker` before the size estimates. -/
theorem mixed_sp_partial_lower (q : ℕ) (hq : 2 ≤ q) (CB : ℝ) (a b : ℕ) (hCB : 0 < CB)
    (hBk : ∀ (h j x y z : ℤ) (M : ℝ), z ≠ 0 →
      0 < ((x : ℝ) + (y : ℝ) * mixedPhi) / (z : ℝ) →
      |(x : ℝ)| ≤ M → |(y : ℝ)| ≤ M → |(z : ℝ)| ≤ M →
      (h : ℝ) * Real.log mixedPhi + (j : ℝ) * Real.log (q : ℝ) +
          Real.log (((x : ℝ) + (y : ℝ) * mixedPhi) / (z : ℝ)) ≠ 0 →
      Real.exp (-(CB * Real.log (M + 2) * Real.log (Real.log (M + 2) + 2) ^ a *
          Real.log (|(h : ℝ)| + |(j : ℝ)| + 2) ^ b)) ≤
        |(h : ℝ) * Real.log mixedPhi + (j : ℝ) * Real.log (q : ℝ) +
          Real.log (((x : ℝ) + (y : ℝ) * mixedPhi) / (z : ℝ))|)
    (D : ℕ) (hD : 1 ≤ D) (n : ℕ) (μ : Fin n → MixedMode) (hn : 1 ≤ n)
    (hμ : ∀ i, (μ i).CoeffOK D) (Hmin Hmax : ℝ)
    (hH : ∀ i, Hmin ≤ (μ i).height q ∧ (μ i).height q ≤ Hmax) (hHmin : 0 ≤ Hmin)
    (hV : ∑ i, (μ i).freq q ≠ 0) (M : ℝ) (hM : M = 3 * n * D * Real.exp (Hmax - Hmin))
    (h0 j0 : ℕ) (hh0 : h0 = ⌊Hmax / Real.log mixedPhi⌋₊) (hj0 : j0 = ⌊Hmax / Real.log q⌋₊) :
    min (Real.exp (-Hmax) / (2 * mixedPhi ^ 2 * M))
        (Real.exp (-Hmax) * Real.exp (-(CB * Real.log (M + 2) * Real.log (Real.log (M + 2) + 2) ^ a *
          Real.log (|((-((h0 : ℤ) + 2) : ℤ) : ℝ)| + |((j0 : ℤ) : ℝ)| + 2) ^ b)) / 2) ≤
      |∑ i, (μ i).freq q| := by
  have hp := mixedPhi_pos
  have hlp := mixed_log_phi_pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hlq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hHH : Hmin ≤ Hmax := (hH ⟨0, by omega⟩).1.trans (hH ⟨0, by omega⟩).2
  have hHmax : 0 ≤ Hmax := hHmin.trans hHH
  set B := Hmax - Hmin with hB
  have heB : 1 ≤ Real.exp B := Real.one_le_exp (by linarith)
  have hMpos : 0 < M := by rw [hM]; positivity
  -- the reference indices
  have hh0le : (h0 : ℝ) * Real.log mixedPhi ≤ Hmax := by
    rw [hh0, ← le_div_iff₀ hlp]; exact Nat.floor_le (div_nonneg hHmax hlp.le)
  have hj0le : (j0 : ℝ) * Real.log q ≤ Hmax := by
    rw [hj0, ← le_div_iff₀ hlq]; exact Nat.floor_le (div_nonneg hHmax hlq.le)
  -- the per-mode facts
  have hmode : ∀ i, MixedSpBelow h0 j0 (μ i) ∧
      |(mixedSpX h0 (μ i) : ℝ)| ≤ 3 * D * Real.exp B ∧
      |(mixedSpY h0 (μ i) : ℝ)| ≤ 3 * D * Real.exp B ∧
      |(mixedSpZ q j0 (μ i) : ℝ)| ≤ D * Real.exp B := by
    intro i
    obtain ⟨hH1, hH2⟩ := hH i
    have hc := hμ i
    generalize μ i = m at hH1 hH2 hc ⊢
    rcases m with ⟨h, a', b'⟩ | ⟨j, c⟩
    · simp only [MixedMode.height] at hH1 hH2
      simp only [MixedMode.CoeffOK] at hc
      have hhle : h ≤ h0 := by
        rw [hh0]; exact Nat.le_floor (by rw [le_div_iff₀ hlp]; exact hH2)
      have ha : |(a' : ℝ)| ≤ D := by
        rw [← Int.cast_abs]; exact_mod_cast (le_max_left _ _).trans hc.2
      have hb : |(b' : ℝ)| ≤ D := by
        rw [← Int.cast_abs]; exact_mod_cast (le_max_right _ _).trans hc.2
      obtain ⟨hX, hY⟩ := mixed_sp_zeck_bounds h0 h a' b' D ha hb
      have hk := mixed_pow_le_exp_height (H := 0) hp hhle hh0le hH1
      have h3D : (0 : ℝ) ≤ 3 * D := by positivity
      refine ⟨hhle, hX.trans (mul_le_mul_of_nonneg_left hk h3D),
        hY.trans (mul_le_mul_of_nonneg_left hk h3D), ?_⟩
      simp only [mixedSpZ, Int.cast_zero, abs_zero]; positivity
    · simp only [MixedMode.height] at hH1 hH2
      simp only [MixedMode.CoeffOK] at hc
      have hjle : j ≤ j0 := by
        rw [hj0]; exact Nat.le_floor (by rw [le_div_iff₀ hlq]; exact hH2)
      have hcD : |(c : ℝ)| ≤ D := by rw [← Int.cast_abs]; exact_mod_cast hc.2
      have hk := mixed_pow_le_exp_height (H := 0) hq0 hjle hj0le hH1
      refine ⟨hjle, ?_, ?_, ?_⟩
      · simp only [mixedSpX, Int.cast_zero, abs_zero]; positivity
      · simp only [mixedSpY, Int.cast_zero, abs_zero]; positivity
      · exact (mixed_sp_ord_bound q j0 j c D hcD).trans
          (mul_le_mul_of_nonneg_left hk (by positivity))
  -- the integers `X, Y, Z`
  set X : ℤ := ∑ i, mixedSpX h0 (μ i) with hXdef
  set Y : ℤ := ∑ i, mixedSpY h0 (μ i) with hYdef
  set Z : ℤ := ∑ i, mixedSpZ q j0 (μ i) with hZdef
  have hXM : |(X : ℝ)| ≤ M := by
    rw [hXdef, Int.cast_sum, hM]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => (hmode i).2.1).trans (le_of_eq ?_)
    simp; ring
  have hYM : |(Y : ℝ)| ≤ M := by
    rw [hYdef, Int.cast_sum, hM]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => (hmode i).2.2.1).trans (le_of_eq ?_)
    simp; ring
  have hZM : |(Z : ℝ)| ≤ M := by
    rw [hZdef, Int.cast_sum, hM]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => (hmode i).2.2.2).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have := Real.exp_pos B
    nlinarith
  have hrepr : ∑ i, (μ i).freq q = (mixedPhi ^ (h0 + 2))⁻¹ * ((X : ℝ) + (Y : ℝ) * mixedPhi) +
      ((q : ℝ) ^ j0)⁻¹ * (Z : ℝ) := by
    rw [Finset.sum_congr rfl fun i _ => mixed_sp_repr q (by omega) h0 j0 (μ i) (hmode i).1,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.sum_mul, hXdef, hYdef, hZdef]
    push_cast
    rfl
  -- the scale factors
  have hpz : Real.exp (-Hmax) / mixedPhi ^ 2 ≤ (mixedPhi ^ (h0 + 2))⁻¹ := by
    rw [← Real.exp_log (pow_pos hp (h0 + 2)), ← Real.exp_neg, Real.log_pow,
      ← Real.exp_log (pow_pos hp 2), Real.log_pow, ← Real.exp_sub]
    refine Real.exp_le_exp.2 ?_
    push_cast
    nlinarith
  have hqz : Real.exp (-Hmax) ≤ ((q : ℝ) ^ j0)⁻¹ := by
    rw [← Real.exp_log (pow_pos hq0 j0), ← Real.exp_neg, Real.log_pow]
    exact Real.exp_le_exp.2 (by linarith)
  set Vz := (mixedPhi ^ (h0 + 2))⁻¹ * ((X : ℝ) + (Y : ℝ) * mixedPhi) with hVz
  set Vo := ((q : ℝ) ^ j0)⁻¹ * (Z : ℝ) with hVo
  rw [hrepr] at hV ⊢
  set Q := CB * Real.log (M + 2) * Real.log (Real.log (M + 2) + 2) ^ a *
    Real.log (|((-((h0 : ℤ) + 2) : ℤ) : ℝ)| + |((j0 : ℤ) : ℝ)| + 2) ^ b with hQ
  have hQ0 : 0 ≤ Q := by
    have h1 : 0 ≤ Real.log (M + 2) := Real.log_nonneg (by linarith)
    have h2 : 0 ≤ Real.log (Real.log (M + 2) + 2) := Real.log_nonneg (by linarith)
    have h3 : 0 ≤ Real.log (|((-((h0 : ℤ) + 2) : ℤ) : ℝ)| + |((j0 : ℤ) : ℝ)| + 2) := by
      have e1 := abs_nonneg ((-((h0 : ℤ) + 2) : ℤ) : ℝ)
      have e2 := abs_nonneg ((j0 : ℤ) : ℝ)
      exact Real.log_nonneg (by linarith)
    rw [hQ]; positivity
  have heQ : Real.exp (-Q) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hmin2 : min (Real.exp (-Hmax) / (2 * mixedPhi ^ 2 * M))
      (Real.exp (-Hmax) * Real.exp (-Q) / 2) ≤ Real.exp (-Hmax) := by
    refine (min_le_right _ _).trans ?_
    have := Real.exp_pos (-Hmax)
    nlinarith
  -- the ordinary part alone
  have hVo_low : Z ≠ 0 → Real.exp (-Hmax) ≤ |Vo| := by
    intro hZ0
    have h1 : (1 : ℝ) ≤ |(Z : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hZ0
    rw [hVo, abs_mul, abs_of_pos (inv_pos.2 (pow_pos hq0 j0))]
    calc Real.exp (-Hmax) ≤ ((q : ℝ) ^ j0)⁻¹ := hqz
      _ = ((q : ℝ) ^ j0)⁻¹ * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (inv_pos.2 (pow_pos hq0 j0)).le
  by_cases hA : (X : ℝ) + (Y : ℝ) * mixedPhi = 0
  · -- only the ordinary part
    have hVz0 : Vz = 0 := by rw [hVz, hA, mul_zero]
    rw [hVz0, zero_add] at hV ⊢
    have hZ0 : Z ≠ 0 := by intro h; apply hV; rw [hVo, h]; simp
    exact hmin2.trans (hVo_low hZ0)
  by_cases hZ : Z = 0
  · -- only the Zeckendorf part
    have hVo0 : Vo = 0 := by rw [hVo, hZ]; simp
    rw [hVo0, add_zero]
    refine (min_le_left _ _).trans ?_
    rw [hVz, abs_mul, abs_of_pos (inv_pos.2 (pow_pos hp _))]
    have hlow := mixed_sp_norm_lower X Y M hXM hYM hA
    calc Real.exp (-Hmax) / (2 * mixedPhi ^ 2 * M)
        = Real.exp (-Hmax) / mixedPhi ^ 2 * (1 / (2 * M)) := by field_simp
      _ ≤ _ := mul_le_mul hpz hlow (by positivity) (inv_pos.2 (pow_pos hp _)).le
  have hVo_ne : Vo ≠ 0 := by
    rw [hVo]; exact mul_ne_zero (inv_ne_zero (pow_ne_zero _ hq0.ne')) (by exact_mod_cast hZ)
  rcases le_or_gt 0 (Vz * Vo) with hsign | hsign
  · -- equal signs
    refine hmin2.trans ((hVo_low hZ).trans ?_)
    rcases le_or_gt 0 Vo with hVo0 | hVo0
    · have hVz0 : 0 ≤ Vz := by
        by_contra hcon; push Not at hcon
        have : Vz * Vo < 0 := mul_neg_of_neg_of_pos hcon (lt_of_le_of_ne hVo0 (Ne.symm hVo_ne))
        linarith
      rw [abs_of_nonneg hVo0, abs_of_nonneg (by linarith)]; linarith
    · have hVz0 : Vz ≤ 0 := by
        by_contra hcon; push Not at hcon
        have : Vz * Vo < 0 := mul_neg_of_pos_of_neg hcon hVo0
        linarith
      rw [abs_of_neg hVo0, abs_of_nonpos (by linarith)]; linarith
  · -- opposite signs: Baker's theorem
    set ρ := -Vz / Vo with hρ
    have hρpos : 0 < ρ := by
      rw [hρ, neg_div, neg_pos, div_neg_iff]
      rcases lt_or_gt_of_ne hVo_ne with h | h
      · left; exact ⟨by nlinarith, h⟩
      · right; exact ⟨by nlinarith, h⟩
    have hVeq : Vz + Vo = -Vo * (Real.exp (Real.log ρ) - 1) := by
      rw [Real.exp_log hρpos, hρ]; field_simp; ring
    have hfac : (-((X : ℝ) + (Y : ℝ) * mixedPhi)) / (Z : ℝ) =
        ρ * (mixedPhi ^ (h0 + 2) / (q : ℝ) ^ j0) := by
      rw [hρ, hVz, hVo]
      have : (Z : ℝ) ≠ 0 := by exact_mod_cast hZ
      have h1 : mixedPhi ^ (h0 + 2) ≠ 0 := pow_ne_zero _ hp.ne'
      have h2 : (q : ℝ) ^ j0 ≠ 0 := pow_ne_zero _ hq0.ne'
      field_simp
    have hpos_frac : 0 < (((-X : ℤ) : ℝ) + ((-Y : ℤ) : ℝ) * mixedPhi) / ((Z : ℤ) : ℝ) := by
      have : (((-X : ℤ) : ℝ) + ((-Y : ℤ) : ℝ) * mixedPhi) = -((X : ℝ) + (Y : ℝ) * mixedPhi) := by
        push_cast; ring
      rw [this, hfac]
      exact mul_pos hρpos (div_pos (pow_pos hp _) (pow_pos hq0 _))
    have hΛeq : (((-((h0 : ℤ) + 2) : ℤ) : ℝ) * Real.log mixedPhi + ((j0 : ℤ) : ℝ) * Real.log q +
        Real.log ((((-X : ℤ) : ℝ) + ((-Y : ℤ) : ℝ) * mixedPhi) / ((Z : ℤ) : ℝ))) =
        Real.log ρ := by
      have : (((-X : ℤ) : ℝ) + ((-Y : ℤ) : ℝ) * mixedPhi) = -((X : ℝ) + (Y : ℝ) * mixedPhi) := by
        push_cast; ring
      rw [this, hfac, Real.log_mul hρpos.ne' (div_pos (pow_pos hp _) (pow_pos hq0 _)).ne',
        Real.log_div (pow_pos hp _).ne' (pow_pos hq0 _).ne', Real.log_pow, Real.log_pow]
      push_cast; ring
    have hΛne : Real.log ρ ≠ 0 := by
      intro h0'
      have : Real.exp (Real.log ρ) - 1 = 0 := by rw [h0', Real.exp_zero]; ring
      apply hV; rw [hVeq, this, mul_zero]
    have hbaker := hBk (-((h0 : ℤ) + 2)) (j0 : ℤ) (-X) (-Y) Z M hZ hpos_frac
      (by rw [Int.cast_neg, abs_neg]; exact hXM) (by rw [Int.cast_neg, abs_neg]; exact hYM) hZM
      (by rw [hΛeq]; exact hΛne)
    rw [hΛeq] at hbaker
    rw [hVeq, abs_mul, abs_neg]
    refine (min_le_right _ _).trans ?_
    have h1 := mixed_exp_sub_one_lower (Real.log ρ)
    have h2 : Real.exp (-Q) ≤ min |Real.log ρ| 1 := le_min hbaker heQ
    have h3 : Real.exp (-Q) / 2 ≤ |Real.exp (Real.log ρ) - 1| := le_trans (by linarith) h1
    calc Real.exp (-Hmax) * Real.exp (-Q) / 2 = Real.exp (-Hmax) * (Real.exp (-Q) / 2) := by ring
      _ ≤ |Vo| * |Real.exp (Real.log ρ) - 1| :=
          mul_le_mul (hVo_low hZ) h3 (by positivity) (abs_nonneg _)

end GelfondSarnak.LocalLaws
