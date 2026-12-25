import GelfondSarnak.PisotNumeration.CSmp3Params
import GelfondSarnak.PisotNumeration.CAlgNorm
import GelfondSarnak.PisotNumeration.CSampReserved
import GelfondSarnak.Geometry.UpperWeyl

/-!
# The root expression and its size

Paper, proof of Proposition `c:arithmetic-sampling`, paragraph "The root test and the
original offsets": "At an upper index `b'` the expression in `c:upper-root` is
`A_0 m_i^s k q_{b'}(1) + A_0 m_g^s β^{−R_*} ℓ ω_c`. Before its multiplier the upper term is
`O(N^{−1+υ})`. The target term is between a constant times `N^{−.21−(d−1)υ}` and a constant
times `N^{−.19+υ}`."

With `q_b(1) = physPoint(−c^{−1}β^{−b})` the character `k` takes the value
`−c^{−1}β^{−b}ξ(k)` (`csmp3_cupRow_pt`). For `ℓ ≠ 0`, `|k|, |ℓ| ≤ N^υ` (`dυ ≤ 1/100`),
`β^b ≥ N` and `δ ∈ [0, 1]`, the quantity
`Λ = c^{−1}(β^{−R_*}ξ(ℓ) + δβ^{−b}ξ(k))` satisfies `N^{−1/4} ≤ |Λ| ≤ N^{−1/6}`
(`csmp3_Lambda_bounds`; we use the cruder exponents `1/4`, `1/6` instead of `.23`, `.16`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Filter

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The character `k` on the scaled coordinate `λ q_b(1)`. -/
theorem csmp3_cupRow_pt (c lam : ℝ) (b : ℕ) (k : Fin (dimP β) → ℤ) :
    cupRow k (fun m => lam * csampPt β c b 1 m) = lam * (-(1 / c) / β ^ b) * xiF β k := by
  unfold cupRow csampPt physPoint xiF
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

/-- Sup norm of an integral row from coordinate bounds. -/
theorem csmp3_norm_le {n : ℕ} {k : Fin n → ℤ} {X : ℝ} (hX : 0 ≤ X)
    (hk : ∀ m, |(k m : ℝ)| ≤ X) : ‖k‖ ≤ X := by
  refine (pi_norm_le_iff_of_nonneg hX).2 fun m => ?_
  rw [Int.norm_eq_abs]
  exact_mod_cast hk m

/-- `‖k‖^{d−1} ≤ N^{1/100}` and `‖k‖ ≤ N^{1/100}` from `|k_m| ≤ N^υ`, `dυ ≤ 1/100`. -/
theorem csmp3_norm_pow_le {N υ : ℝ} (hN : 1 ≤ N) (hυ : 0 ≤ υ)
    (hdυ : (dimP β : ℝ) * υ ≤ 1 / 100) {k : Fin (dimP β) → ℤ}
    (hk : ∀ m, |(k m : ℝ)| ≤ N ^ υ) :
    ‖k‖ ≤ N ^ (1 / 100 : ℝ) ∧ ‖k‖ ^ (dimP β - 1) ≤ N ^ (1 / 100 : ℝ) := by
  have hN0 : 0 < N := by linarith
  have hn := csmp3_norm_le (by positivity) hk
  have hd1 : (1 : ℝ) ≤ dimP β := by
    have := calg_dimP_pos (β := β); exact_mod_cast this
  have hυ1 : υ ≤ 1 / 100 := by nlinarith
  refine ⟨hn.trans (Real.rpow_le_rpow_of_exponent_le hN hυ1), ?_⟩
  calc ‖k‖ ^ (dimP β - 1) ≤ (N ^ υ) ^ (dimP β - 1) := pow_le_pow_left₀ (norm_nonneg _) hn _
    _ = N ^ (υ * ((dimP β - 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    _ ≤ N ^ (1 / 100 : ℝ) := by
        refine Real.rpow_le_rpow_of_exponent_le hN ?_
        have : ((dimP β - 1 : ℕ) : ℝ) ≤ dimP β := by exact_mod_cast Nat.sub_le _ _
        nlinarith

/-- Paper: c:arithmetic-sampling (root test). Size of the root expression. -/
theorem csmp3_Lambda_bounds (hP : IsPisot β) {c : ℝ} (hc : c ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 100) :
    ∃ N₀ : ℝ, 1 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N → ∀ υ : ℝ, 0 ≤ υ → (dimP β : ℝ) * υ ≤ 1 / 100 →
      ∀ (b : ℕ), N ≤ β ^ b → ∀ (δ : ℝ), 0 ≤ δ → δ ≤ 1 →
      ∀ k ℓ : Fin (dimP β) → ℤ, (∀ m, |(k m : ℝ)| ≤ N ^ υ) → ℓ ≠ 0 →
        (∀ m, |(ℓ m : ℝ)| ≤ N ^ υ) →
        N ^ (-(1 / 4 : ℝ)) ≤ |(-(1 / c) / β ^ csampRstar β ε N) * xiF β ℓ +
            δ * ((-(1 / c) / β ^ b) * xiF β k)| ∧
        |(-(1 / c) / β ^ csampRstar β ε N) * xiF β ℓ +
            δ * ((-(1 / c) / β ^ b) * xiF β k)| ≤ N ^ (-(1 / 6 : ℝ)) := by
  obtain ⟨cT, CT, hcT, hCT, hTD⟩ := calg_trace_dual_real (β := β)
  obtain ⟨N₁, hN₁1, hpow⟩ := csmp3_pow_facts hP hε 0
  have hc0 : 0 < |c| := abs_pos.mpr hc
  have ev := (eventually_ge_atTop N₁).and <|
    (csamp_ev_mul_le (2 * |c| / cT) (p := -(1 / 4 : ℝ)) (q := -(23 / 100)) (by norm_num)).and <|
    (csamp_ev_mul_le (2 * CT / cT) (p := -(99 / 100 : ℝ)) (q := -(23 / 100)) (by norm_num)).and
    (csamp_ev_mul_le (2 * CT / |c|) (p := -(19 / 100 : ℝ)) (q := -(1 / 6)) (by norm_num))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ev
  refine ⟨max N₀ 1, le_max_right _ _, fun N hN υ hυ hdυ b hb δ hδ0 hδ1 k ℓ hk hℓ0 hℓ => ?_⟩
  obtain ⟨hNN₁, e1, e2, e3⟩ := hN₀ N (le_trans (le_max_left _ _) hN)
  obtain ⟨-, -, -, hRl, hRu, -, -, -⟩ := hpow N hNN₁
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN0 : 0 < N := by linarith
  have hβ0 : 0 < β := by linarith [hP.2.1]
  obtain ⟨hk1, -⟩ := csmp3_norm_pow_le hN1 hυ hdυ hk
  obtain ⟨hl1, hl2⟩ := csmp3_norm_pow_le hN1 hυ hdυ hℓ
  set p := β ^ csampRstar β ε N with hp
  set q := β ^ b with hq
  have hp0 : 0 < p := by positivity
  have hq0 : 0 < q := by positivity
  -- bounds on `ξ`
  have hXl : cT * N ^ (-(1 / 100 : ℝ)) ≤ |xiF β ℓ| := by
    have h := (hTD ℓ).2 hℓ0
    have hpos : 0 < ‖ℓ‖ ^ (dimP β - 1) := pow_pos (norm_pos_iff.2 hℓ0) _
    have h2 : cT ≤ |xiF β ℓ| * N ^ (1 / 100 : ℝ) :=
      h.trans (mul_le_mul_of_nonneg_left hl2 (abs_nonneg _))
    rw [Real.rpow_neg hN0.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    exact h2
  have hXu : |xiF β ℓ| ≤ CT * N ^ (1 / 100 : ℝ) :=
    (hTD ℓ).1.trans (mul_le_mul_of_nonneg_left hl1 hCT.le)
  have hYu : |xiF β k| ≤ CT * N ^ (1 / 100 : ℝ) :=
    (hTD k).1.trans (mul_le_mul_of_nonneg_left hk1 hCT.le)
  -- the two terms
  have hx : |(-(1 / c) / p) * xiF β ℓ| = |xiF β ℓ| / (|c| * p) := by
    rw [abs_mul, abs_div, abs_neg, abs_div, abs_one, abs_of_pos hp0]; field_simp
  have hy : |δ * ((-(1 / c) / q) * xiF β k)| ≤ |xiF β k| / (|c| * q) := by
    rw [abs_mul, abs_mul, abs_div, abs_neg, abs_div, abs_one, abs_of_pos hq0,
      abs_of_nonneg hδ0]
    have : 1 / |c| / q * |xiF β k| = |xiF β k| / (|c| * q) := by field_simp
    rw [← this]
    exact mul_le_of_le_one_left (by positivity) hδ1
  -- exponent bookkeeping
  have hNa : ∀ a b : ℝ, N ^ a * N ^ b = N ^ (a + b) := fun a b => (Real.rpow_add hN0 a b).symm
  have hxl : cT / |c| * N ^ (-(23 / 100 : ℝ)) ≤ |xiF β ℓ| / (|c| * p) := by
    rw [le_div_iff₀ (by positivity)]
    calc cT / |c| * N ^ (-(23 / 100 : ℝ)) * (|c| * p)
        ≤ cT / |c| * N ^ (-(23 / 100 : ℝ)) * (|c| * N ^ (1 / 5 + 2 * ε)) := by gcongr
      _ = cT * (N ^ (-(23 / 100 : ℝ)) * N ^ (1 / 5 + 2 * ε)) := by field_simp
      _ ≤ cT * N ^ (-(1 / 100 : ℝ)) := by
          rw [hNa]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)) hcT.le
      _ ≤ |xiF β ℓ| := hXl
  have hxu : |xiF β ℓ| / (|c| * p) ≤ CT / |c| * N ^ (-(19 / 100 : ℝ)) := by
    rw [div_le_iff₀ (by positivity)]
    calc |xiF β ℓ| ≤ CT * N ^ (1 / 100 : ℝ) := hXu
      _ = CT / |c| * N ^ (-(19 / 100 : ℝ)) * (|c| * N ^ (1 / 5 : ℝ)) := by
          rw [show CT / |c| * N ^ (-(19 / 100 : ℝ)) * (|c| * N ^ (1 / 5 : ℝ)) =
            CT * (N ^ (-(19 / 100 : ℝ)) * N ^ (1 / 5 : ℝ)) by field_simp, hNa]
          norm_num
      _ ≤ _ := by gcongr
  have hyu : |xiF β k| / (|c| * q) ≤ CT / |c| * N ^ (-(99 / 100 : ℝ)) := by
    rw [div_le_iff₀ (by positivity)]
    calc |xiF β k| ≤ CT * N ^ (1 / 100 : ℝ) := hYu
      _ = CT / |c| * N ^ (-(99 / 100 : ℝ)) * (|c| * N) := by
          rw [show CT / |c| * N ^ (-(99 / 100 : ℝ)) * (|c| * N) =
            CT * (N ^ (-(99 / 100 : ℝ)) * N ^ (1 : ℝ)) by rw [Real.rpow_one]; field_simp, hNa]
          norm_num
      _ ≤ _ := by gcongr
  set X := (-(1 / c) / p) * xiF β ℓ
  set Y := δ * ((-(1 / c) / q) * xiF β k)
  have hYs : |Y| ≤ CT / |c| * N ^ (-(99 / 100 : ℝ)) := hy.trans hyu
  constructor
  · have htri : |X| - |Y| ≤ |X + Y| := by
      have := abs_sub_abs_le_abs_sub X (-Y); rwa [abs_neg, sub_neg_eq_add] at this
    have e1' : N ^ (-(1 / 4 : ℝ)) ≤ cT / (2 * |c|) * N ^ (-(23 / 100 : ℝ)) := by
      have : 2 * |c| / cT * N ^ (-(1 / 4 : ℝ)) * (cT / (2 * |c|)) =
          N ^ (-(1 / 4 : ℝ)) := by field_simp
      nlinarith [mul_le_mul_of_nonneg_right e1 (by positivity : (0 : ℝ) ≤ cT / (2 * |c|))]
    have e2' : CT / |c| * N ^ (-(99 / 100 : ℝ)) ≤ cT / (2 * |c|) * N ^ (-(23 / 100 : ℝ)) := by
      have : 2 * CT / cT * N ^ (-(99 / 100 : ℝ)) * (cT / (2 * |c|)) =
          CT / |c| * N ^ (-(99 / 100 : ℝ)) := by field_simp
      nlinarith [mul_le_mul_of_nonneg_right e2 (by positivity : (0 : ℝ) ≤ cT / (2 * |c|))]
    have : cT / |c| * N ^ (-(23 / 100 : ℝ)) =
        2 * (cT / (2 * |c|) * N ^ (-(23 / 100 : ℝ))) := by field_simp
    rw [hx] at htri
    linarith
  · have htri := abs_add_le X Y
    rw [hx] at htri
    have : CT / |c| * N ^ (-(99 / 100 : ℝ)) ≤ CT / |c| * N ^ (-(19 / 100 : ℝ)) := by
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)) (by positivity)
    have e3' : 2 * (CT / |c| * N ^ (-(19 / 100 : ℝ))) ≤ N ^ (-(1 / 6 : ℝ)) := by
      have : 2 * CT / |c| * N ^ (-(19 / 100 : ℝ)) = 2 * (CT / |c| * N ^ (-(19 / 100 : ℝ))) := by
        ring
      linarith
    linarith

end GelfondSarnak.PisotNumeration
