import GelfondSarnak.Supplements.PowerPhaseJet

/-!
# Paper: `b:power-phase-single`, the derivatives of `D_{m₁} - D_{m₂}`

For the Type-II sums of `b:power-phase-single`, the phase is
`D_{m₁}(y) - D_{m₂}(y)` with `D_m(y) = α (m y + j)^c`. Its `k`-th derivative is
`α (c)_k (φ(m₁) - φ(m₂))` with `φ(μ) = μ^k (μ y + j)^{c-k}`, and
`φ'(μ) = μ^{k-1} (μ y + j)^{c-k-1} (c μ y + k j)` (the formula for `∂_m D_m^{(k)}` in the paper).
By the mean value theorem, for `m₁ ≠ m₂` in `[M, 2M]`, `y ∈ [Y, 2Y]`, `X/4 ≤ MY ≤ 2X` and small
`j`, it has a fixed sign and size comparable to `|α| |m₁ - m₂| X^c / (M Y^k)`.
-/

set_option autoImplicit false

noncomputable section

open Set
open scoped BigOperators

namespace GelfondSarnak.Supplements

open PowerTransfer

/-- `z^p` for `z ∈ [a X, b X]`, `0 < a`: lower bound. -/
theorem pp_rpow_between_lower {X z a b : ℝ} (hX : 0 < X) (ha : 0 < a) (hlo : a * X ≤ z)
    (hhi : z ≤ b * X) (p : ℝ) : min (a ^ p) (b ^ p) * X ^ p ≤ z ^ p := by
  have hz : 0 < z := lt_of_lt_of_le (mul_pos ha hX) hlo
  have ht : z = (z / X) * X := by field_simp
  have hta : a ≤ z / X := (le_div_iff₀ hX).mpr hlo
  have htb : z / X ≤ b := (div_le_iff₀ hX).mpr hhi
  have htpos : 0 < z / X := div_pos hz hX
  rw [ht, Real.mul_rpow htpos.le hX.le]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hX.le p)
  by_cases hp : 0 ≤ p
  · exact (min_le_left _ _).trans (Real.rpow_le_rpow ha.le hta hp)
  · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos htpos htb (le_of_not_ge hp))

/-- `z^p` for `z ∈ [a X, b X]`, `0 < a`: upper bound. -/
theorem pp_rpow_between_upper {X z a b : ℝ} (hX : 0 < X) (ha : 0 < a) (hlo : a * X ≤ z)
    (hhi : z ≤ b * X) (p : ℝ) : z ^ p ≤ max (a ^ p) (b ^ p) * X ^ p := by
  have hz : 0 < z := lt_of_lt_of_le (mul_pos ha hX) hlo
  have ht : z = (z / X) * X := by field_simp
  have hta : a ≤ z / X := (le_div_iff₀ hX).mpr hlo
  have htb : z / X ≤ b := (div_le_iff₀ hX).mpr hhi
  have htpos : 0 < z / X := div_pos hz hX
  rw [ht, Real.mul_rpow htpos.le hX.le]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hX.le p)
  by_cases hp : 0 ≤ p
  · exact (Real.rpow_le_rpow htpos.le htb hp).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos ha hta (le_of_not_ge hp)).trans (le_max_left _ _)

/-- The derivative in the multiplier: `∂_μ (μ^k (μ y + j)^{c-k}) = μ^{k-1} (μ y + j)^{c-k-1}
(c μ y + k j)`. -/
theorem pp_multiplier_hasDerivAt (c j y : ℝ) {k : ℕ} (hk : 1 ≤ k) {μ : ℝ}
    (hpos : 0 < μ * y + j) :
    HasDerivAt (fun ν : ℝ => ν ^ k * (ν * y + j) ^ (c - k))
      (μ ^ (k - 1) * (μ * y + j) ^ (c - k - 1) * (c * μ * y + k * j)) μ := by
  have hlin : HasDerivAt (fun ν : ℝ => ν * y + j) y μ := by
    simpa using ((hasDerivAt_id μ).mul_const y).add_const j
  have hr := hlin.rpow_const (p := c - k) (Or.inl hpos.ne')
  have hd := (hasDerivAt_pow k μ).mul hr
  convert hd using 1
  have hP : (μ * y + j) ^ (c - k) = (μ * y + j) ^ (c - k - 1) * (μ * y + j) := by
    have h := Real.rpow_add_one hpos.ne' (c - k - 1)
    rwa [sub_add_cancel] at h
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n + 1 := ⟨k - 1, by omega⟩
  rw [hP, Nat.add_sub_cancel, pow_succ]
  push_cast
  ring

/-- The mean value theorem in the multiplier. -/
theorem pp_multiplier_mvt (c j y : ℝ) {k : ℕ} (hk : 1 ≤ k) {m₁ m₂ : ℝ} (hne : m₁ ≠ m₂)
    (hpos : ∀ μ ∈ Icc (min m₁ m₂) (max m₁ m₂), 0 < μ * y + j) :
    ∃ ξ ∈ Ioo (min m₁ m₂) (max m₁ m₂),
      m₁ ^ k * (m₁ * y + j) ^ (c - k) - m₂ ^ k * (m₂ * y + j) ^ (c - k) =
        (m₁ - m₂) * (ξ ^ (k - 1) * (ξ * y + j) ^ (c - k - 1) * (c * ξ * y + k * j)) := by
  set φ : ℝ → ℝ := fun ν => ν ^ k * (ν * y + j) ^ (c - k) with hφ
  set ψ : ℝ → ℝ := fun ν => ν ^ (k - 1) * (ν * y + j) ^ (c - k - 1) * (c * ν * y + k * j)
    with hψ
  have hderiv : ∀ ν ∈ Icc (min m₁ m₂) (max m₁ m₂), HasDerivAt φ (ψ ν) ν :=
    fun ν hν => pp_multiplier_hasDerivAt c j y hk (hpos ν hν)
  have hcont : ContinuousOn φ (Icc (min m₁ m₂) (max m₁ m₂)) :=
    fun ν hν => (hderiv ν hν).continuousAt.continuousWithinAt
  have hlt : min m₁ m₂ < max m₁ m₂ := min_lt_max.mpr hne
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ ψ hlt hcont
    (fun ν hν => hderiv ν (Ioo_subset_Icc_self hν))
  refine ⟨ξ, hξ, ?_⟩
  change φ m₁ - φ m₂ = (m₁ - m₂) * ψ ξ
  have hden : max m₁ m₂ - min m₁ m₂ ≠ 0 := sub_ne_zero.mpr hlt.ne'
  rw [hslope]
  rcases lt_or_gt_of_ne hne with h | h
  · rw [min_eq_left h.le, max_eq_right h.le] at hden ⊢
    field_simp
    ring
  · rw [min_eq_right h.le, max_eq_left h.le] at hden ⊢
    field_simp

/-- The lower constant of the Type-II derivative bounds. -/
def ppLowerII (c : ℝ) (k : ℕ) : ℝ :=
  min ((1 / 8 : ℝ) ^ (c - k - 1)) ((9 : ℝ) ^ (c - k - 1)) * (c / 8) / 4 ^ k

/-- The upper constant of the Type-II derivative bounds. -/
def ppUpperII (c : ℝ) (k : ℕ) : ℝ :=
  max ((1 / 8 : ℝ) ^ (c - k - 1)) ((9 : ℝ) ^ (c - k - 1)) * (9 * c) * 4 ^ k

theorem ppLowerII_pos {c : ℝ} (hc : 0 < c) (k : ℕ) : 0 < ppLowerII c k := by
  unfold ppLowerII
  have h1 : 0 < min ((1 / 8 : ℝ) ^ (c - k - 1)) ((9 : ℝ) ^ (c - k - 1)) :=
    lt_min (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _)
  positivity

theorem ppUpperII_nonneg {c : ℝ} (hc : 0 < c) (k : ℕ) : 0 ≤ ppUpperII c k := by
  unfold ppUpperII
  have h1 : 0 ≤ max ((1 / 8 : ℝ) ^ (c - k - 1)) ((9 : ℝ) ^ (c - k - 1)) :=
    le_max_of_le_left (Real.rpow_nonneg (by norm_num) _)
  positivity

/-- Bounds for `φ'(ξ)`, `ξ ∈ [M, 2M]`, `y ∈ [Y, 2Y]`. -/
theorem pp_multiplier_derivative_bounds {c j X M Y ξ y : ℝ} (k : ℕ) (hk : 1 ≤ k) (hc : 0 < c)
    (hX : 0 < X) (hM : 0 < M) (hY : 0 < Y) (hMY1 : X ≤ 4 * (M * Y)) (hMY2 : M * Y ≤ 2 * X)
    (hj : |j| ≤ X / 8) (hkj : (k : ℝ) * |j| ≤ c * X / 8) (hξ : M ≤ ξ) (hξ' : ξ ≤ 2 * M)
    (hy : Y ≤ y) (hy' : y ≤ 2 * Y) :
    ppLowerII c k * X ^ c / M / Y ^ k ≤
        ξ ^ (k - 1) * (ξ * y + j) ^ (c - k - 1) * (c * ξ * y + k * j) ∧
      ξ ^ (k - 1) * (ξ * y + j) ^ (c - k - 1) * (c * ξ * y + k * j) ≤
        ppUpperII c k * X ^ c / M / Y ^ k := by
  have hj' := abs_le.mp hj
  have hkj' : -(c * X / 8) ≤ (k : ℝ) * j ∧ (k : ℝ) * j ≤ c * X / 8 := by
    have h := abs_mul (k : ℝ) j
    rw [Nat.abs_cast] at h
    exact abs_le.mp (h ▸ hkj)
  have hξy1 : M * Y ≤ ξ * y := mul_le_mul hξ hy hY.le (hM.le.trans hξ)
  have hξy2 : ξ * y ≤ 4 * (M * Y) := by
    have := mul_le_mul hξ' hy' (hY.le.trans hy) (by linarith)
    linarith
  have hz1 : (1 / 8 : ℝ) * X ≤ ξ * y + j := by linarith
  have hz2 : ξ * y + j ≤ 9 * X := by linarith
  have hw1 : c / 8 * X ≤ c * ξ * y + k * j := by
    have : c * (X / 4) ≤ c * (ξ * y) := mul_le_mul_of_nonneg_left (by linarith) hc.le
    nlinarith
  have hw2 : c * ξ * y + k * j ≤ 9 * c * X := by
    have : c * (ξ * y) ≤ c * (8 * X) := mul_le_mul_of_nonneg_left (by linarith) hc.le
    nlinarith
  set p : ℝ := c - k - 1 with hp
  have hzlo := pp_rpow_between_lower hX (by norm_num) hz1 hz2 p
  have hzhi := pp_rpow_between_upper hX (by norm_num) hz1 hz2 p
  have hXp : X ^ p * X = X ^ c / X ^ k := by
    rw [hp, sub_sub, Real.rpow_sub hX, Real.rpow_add hX, Real.rpow_one, Real.rpow_natCast]
    field_simp
  have hξpos : 0 < ξ := hM.trans_le hξ
  have hMk : M ^ (k - 1) * (X ^ p * X) = X ^ c / M * (M / X) ^ k := by
    rw [hXp, div_pow]
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    field_simp
    ring
  have hMX1 : 1 / (4 * Y) ≤ M / X := by
    rw [div_le_div_iff₀ (by positivity) hX]; linarith
  have hMX2 : M / X ≤ 2 / Y := by
    rw [div_le_div_iff₀ hX hY]; linarith
  have hMXk1 : (1 / (4 * Y)) ^ k ≤ (M / X) ^ k := pow_le_pow_left₀ (by positivity) hMX1 k
  have hMXk2 : (M / X) ^ k ≤ (2 / Y) ^ k := pow_le_pow_left₀ (by positivity) hMX2 k
  have hξk1 : M ^ (k - 1) ≤ ξ ^ (k - 1) := pow_le_pow_left₀ hM.le hξ _
  have hξk2 : ξ ^ (k - 1) ≤ (2 * M) ^ (k - 1) := pow_le_pow_left₀ hξpos.le hξ' _
  have h2M : (2 * M) ^ (k - 1) ≤ 2 ^ k * M ^ (k - 1) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
      (pow_nonneg hM.le _)
  set mn : ℝ := min ((1 / 8 : ℝ) ^ p) ((9 : ℝ) ^ p) with hmn
  set mx : ℝ := max ((1 / 8 : ℝ) ^ p) ((9 : ℝ) ^ p) with hmx
  have hmnpos : 0 < mn :=
    lt_min (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _)
  have hmxpos : 0 < mx := hmnpos.trans_le min_le_max
  have hzp : 0 ≤ (ξ * y + j) ^ p := Real.rpow_nonneg (by linarith) _
  have hw0 : 0 ≤ c * ξ * y + k * j := le_trans (by positivity) hw1
  have hXc : 0 < X ^ c := Real.rpow_pos_of_pos hX c
  have hXpp : 0 ≤ X ^ p := Real.rpow_nonneg hX.le p
  constructor
  · calc ppLowerII c k * X ^ c / M / Y ^ k
        = mn * (c / 8) * (X ^ c / M * (1 / (4 * Y)) ^ k) := by
          unfold ppLowerII
          rw [← hp, ← hmn, div_pow, mul_pow, one_pow]
          field_simp
      _ ≤ mn * (c / 8) * (X ^ c / M * (M / X) ^ k) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hMXk1 (div_nonneg hXc.le hM.le)
      _ = M ^ (k - 1) * (mn * X ^ p) * (c / 8 * X) := by rw [← hMk]; ring
      _ ≤ ξ ^ (k - 1) * (ξ * y + j) ^ p * (c * ξ * y + k * j) := by
          apply mul_le_mul (mul_le_mul hξk1 hzlo (by positivity) (pow_nonneg hξpos.le _)) hw1
            (by positivity) (mul_nonneg (pow_nonneg hξpos.le _) hzp)
  · calc ξ ^ (k - 1) * (ξ * y + j) ^ p * (c * ξ * y + k * j)
        ≤ (2 ^ k * M ^ (k - 1)) * (mx * X ^ p) * (9 * c * X) := by
          apply mul_le_mul (mul_le_mul (hξk2.trans h2M) hzhi hzp (by positivity)) hw2 hw0
            (by positivity)
      _ = 2 ^ k * mx * (9 * c) * (X ^ c / M * (M / X) ^ k) := by rw [← hMk]; ring
      _ ≤ 2 ^ k * mx * (9 * c) * (X ^ c / M * (2 / Y) ^ k) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hMXk2 (div_nonneg hXc.le hM.le)
      _ = ppUpperII c k * X ^ c / M / Y ^ k := by
          unfold ppUpperII
          rw [← hp, ← hmx, div_pow, show (4 : ℝ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num]
          field_simp

/-- Paper: `b:power-phase-single`, proof (Type II). For `m₁ ≠ m₂` in `[M, 2M]`, the `k`-th
derivative of `D_{m₁} - D_{m₂}` has a fixed sign on `[Y, 2Y]` and size between
`ℓ V / Y^k` and `u V / Y^k`, `V = |α| |m₁ - m₂| X^c / M`. -/
theorem pp_diff_signedBounds {c α j X M Y m₁ m₂ : ℝ} (k : ℕ) (hk : 1 ≤ k) (hc : 0 < c)
    (hX : 0 < X) (hM : 0 < M) (hY : 0 < Y) (hMY1 : X ≤ 4 * (M * Y)) (hMY2 : M * Y ≤ 2 * X)
    (hj : |j| ≤ X / 8) (hkj : (k : ℝ) * |j| ≤ c * X / 8)
    (hm₁ : M ≤ m₁) (hm₁' : m₁ ≤ 2 * M) (hm₂ : M ≤ m₂) (hm₂' : m₂ ≤ 2 * M) (hne : m₁ ≠ m₂)
    (s : Set ℝ) (hs : ∀ y ∈ s, Y ≤ y ∧ y ≤ 2 * Y) :
    SignedBoundsOn (fun y => ppJet c α j m₁ k y - ppJet c α j m₂ k y) s
      (|fallingCoefficient c k| * ppLowerII c k * (|α| * |m₁ - m₂| * X ^ c / M) / Y ^ k)
      (|fallingCoefficient c k| * ppUpperII c k * (|α| * |m₁ - m₂| * X ^ c / M) / Y ^ k) := by
  have hj' := abs_le.mp hj
  set s₀ := α * fallingCoefficient c k * (m₁ - m₂) with hs₀
  have hrep : ∀ y ∈ s, ∃ ψ : ℝ, ppLowerII c k * X ^ c / M / Y ^ k ≤ ψ ∧
      ψ ≤ ppUpperII c k * X ^ c / M / Y ^ k ∧
      ppJet c α j m₁ k y - ppJet c α j m₂ k y = s₀ * ψ := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := hs y hy
    have hposμ : ∀ μ ∈ Icc (min m₁ m₂) (max m₁ m₂), 0 < μ * y + j := by
      intro μ hμ
      have hμM : M ≤ μ := le_trans (le_min hm₁ hm₂) hμ.1
      have : M * Y ≤ μ * y := mul_le_mul hμM hy1 hY.le (hM.le.trans hμM)
      linarith
    obtain ⟨ξ, hξ, heq⟩ := pp_multiplier_mvt c j y hk hne hposμ
    have hξM : M ≤ ξ := le_trans (le_min hm₁ hm₂) hξ.1.le
    have hξM' : ξ ≤ 2 * M := le_trans hξ.2.le (max_le hm₁' hm₂')
    obtain ⟨hlo, hhi⟩ :=
      pp_multiplier_derivative_bounds k hk hc hX hM hY hMY1 hMY2 hj hkj hξM hξM' hy1 hy2
    refine ⟨_, hlo, hhi, ?_⟩
    have hD : ppJet c α j m₁ k y - ppJet c α j m₂ k y = α * fallingCoefficient c k *
        (m₁ ^ k * (m₁ * y + j) ^ (c - k) - m₂ ^ k * (m₂ * y + j) ^ (c - k)) := by
      unfold ppJet; ring
    rw [hD, heq, hs₀]
    ring
  have habs : |s₀| = |fallingCoefficient c k| * (|α| * |m₁ - m₂|) := by
    rw [hs₀, abs_mul, abs_mul]; ring
  have hL : |fallingCoefficient c k| * ppLowerII c k * (|α| * |m₁ - m₂| * X ^ c / M) / Y ^ k =
      |s₀| * (ppLowerII c k * X ^ c / M / Y ^ k) := by
    rw [habs]; ring
  have hU : |fallingCoefficient c k| * ppUpperII c k * (|α| * |m₁ - m₂| * X ^ c / M) / Y ^ k =
      |s₀| * (ppUpperII c k * X ^ c / M / Y ^ k) := by
    rw [habs]; ring
  rw [hL, hU]
  by_cases h0 : 0 ≤ s₀
  · left
    intro y hy
    obtain ⟨ψ, h1, h2, h3⟩ := hrep y hy
    rw [abs_of_nonneg h0]
    dsimp only
    rw [h3]
    exact ⟨mul_le_mul_of_nonneg_left h1 h0, mul_le_mul_of_nonneg_left h2 h0⟩
  · right
    have hneg : s₀ < 0 := lt_of_not_ge h0
    intro y hy
    obtain ⟨ψ, h1, h2, h3⟩ := hrep y hy
    rw [abs_of_neg hneg]
    dsimp only
    rw [h3]
    constructor
    · have := mul_le_mul_of_nonpos_left h2 hneg.le
      linarith
    · have := mul_le_mul_of_nonpos_left h1 hneg.le
      linarith

end GelfondSarnak.Supplements
