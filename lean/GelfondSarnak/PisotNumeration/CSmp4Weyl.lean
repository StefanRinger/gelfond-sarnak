import GelfondSarnak.GRH.PolynomialRationalWeyl
import GelfondSarnak.PisotNumeration.CTermMarkWeyl
import GelfondSarnak.PisotNumeration.CSampReserved

/-!
# Weyl sums with an intermediate leading coefficient

Paper, proof of Proposition `c:arithmetic-sampling`, "Terminal words and the order of
replacement": "A Dirichlet approximant with denominator at most `(Y')^s X^{−d_*/3}` must have
reduced denominator `q > X^{d_*/4}` … The rational Weyl estimate gives mean `O(X^{−100dχ})`,
since `q^{−1} + (Y')^{−1} + q(Y')^{−s} ≪ X^{−d_*/4}`. For `s = 1` the same conclusion follows
from the geometric sum."

For a real polynomial of degree `≤ s` whose leading coefficient satisfies
`L^{η−s} ≤ |a| ≤ L^{−η}`, the interval mean over `L` consecutive integers is power-small in
`L`:
* `csmp4_weyl_one` (`s = 1`, geometric sum);
* `csmp4_weyl_two` (`s ≥ 2`, Dirichlet approximation with denominator `≤ B^{s−1}L^{1−θ}` and
  `interval_weyl_rational_window` with the range `B = ⌊L^{1−θ}⌋`, `θ = η/(4s)`);
* `csmp4_weyl_mid`: both cases, `‖mean‖ ≤ L^{−κ}`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open Polynomial Filter GelfondSarnak.GRH

/-- Degree one: the geometric sum. -/
theorem csmp4_weyl_one {L : ℕ} (hL : 0 < L) (A : ℤ) (φ : ℝ[X]) (hφ : φ.natDegree ≤ 1)
    {η : ℝ} (hlo : (L : ℝ) ^ (η - 1) ≤ |φ.coeff 1|) (hhi : |φ.coeff 1| < 1 / 2) :
    ‖intervalMean A L (fun y => e (φ.eval (y : ℝ)))‖ ≤ (L : ℝ) ^ (-η) / 2 := by
  have hfun : (fun y : ℤ => e (φ.eval (y : ℝ))) = fun y : ℤ => e (φ.coeff 1 * y + φ.coeff 0) := by
    funext y
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hφ]
    simp
  rw [hfun]
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hpos : 0 < (L : ℝ) ^ (η - 1) := Real.rpow_pos_of_pos hLr _
  refine (norm_intervalMean_linear_le_of_lower hL A _ _ _ hpos
    (by rw [cterm_circleNorm_of_abs_lt hhi]; exact hlo)).trans (le_of_eq ?_)
  have h1 : (L : ℝ) * (L : ℝ) ^ (η - 1) = (L : ℝ) ^ η := by
    rw [Real.rpow_sub_one hLr.ne']; field_simp
  rw [mul_assoc, h1, Real.rpow_neg hLr.le]
  field_simp

/-- `log x ≤ (1 + s/δ) x^δ` style bound: `1 + s log x ≤ (1 + s/δ) x^δ` for `x ≥ 1`. -/
theorem csmp4_log_le {x δ : ℝ} (hx : 1 ≤ x) (hδ : 0 < δ) (s : ℕ) :
    1 + s * Real.log x ≤ (1 + s / δ) * x ^ δ := by
  have h1 := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ x) hδ
  have h2 : (1 : ℝ) ≤ x ^ δ := Real.one_le_rpow hx hδ.le
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have : (s : ℝ) * Real.log x ≤ s / δ * x ^ δ := by
    calc (s : ℝ) * Real.log x ≤ s * (x ^ δ / δ) := mul_le_mul_of_nonneg_left h1 hs
      _ = s / δ * x ^ δ := by ring
  nlinarith

/-- Dirichlet approximation of a small nonzero real by a fraction of denominator `≥ 2`. -/
theorem csmp4_dirichlet {a : ℝ} {QD : ℕ} (hQD : 0 < QD) (ha0 : 0 < |a|) (ha : |a| < 1 / 2)
    (hbig : 2 / |a| < QD + 1) :
    ∃ r : ℚ, 2 ≤ r.den ∧ (r.den : ℝ) ≤ QD ∧ |a - r| ≤ 1 / (r.den : ℝ) ^ 2 ∧
      1 / (r.den : ℝ) ≤ 2 * |a| := by
  have hsmall : 1 / ((QD : ℝ) + 1) < |a| / 2 := by
    rw [div_lt_iff₀ ha0] at hbig
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  obtain ⟨j, k, hk0, hkQ, hjk⟩ := Real.exists_int_int_abs_mul_sub_le a hQD
  have hk0' : (0 : ℝ) < k := by exact_mod_cast hk0
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  have hkQ' : (k : ℝ) ≤ QD := by exact_mod_cast hkQ
  have hj0 : j ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero, sub_zero, abs_mul] at hjk
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by rw [abs_of_pos hk0']; exact hk1
    have h2 : |a| ≤ |(k : ℝ)| * |a| := le_mul_of_one_le_left (abs_nonneg a) h1
    linarith
  set r : ℚ := (j : ℚ) / k with hr
  have hrj : r = Rat.divInt j k := by rw [hr, Rat.divInt_eq_div]
  have hden_le : (r.den : ℤ) ≤ k := by
    have := Rat.den_dvd j k
    rw [← hrj] at this
    exact Int.le_of_dvd hk0 this
  have hden_le' : (r.den : ℝ) ≤ k := by exact_mod_cast hden_le
  have hden0 : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have hrval : (r : ℝ) = j / k := by rw [hr]; push_cast; ring
  have hdist : |a - r| ≤ 1 / (k * ((QD : ℝ) + 1)) := by
    rw [hrval]
    have : a - j / k = (k * a - j) / k := by field_simp
    rw [this, abs_div, abs_of_pos hk0', div_le_iff₀ hk0']
    calc |(k : ℝ) * a - j| ≤ 1 / ((QD : ℝ) + 1) := hjk
      _ = 1 / (k * ((QD : ℝ) + 1)) * k := by field_simp
  have hdist2 : |a - r| ≤ 1 / (r.den : ℝ) ^ 2 := by
    refine hdist.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul, sq]
    exact mul_le_mul hden_le' (by linarith) hden0.le hk0'.le
  have hdist3 : |a - r| ≤ |a| / 2 := by
    refine hdist.trans (le_trans ?_ hsmall.le)
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
    nlinarith
  have hrne : r ≠ 0 := by
    rw [hr]; exact div_ne_zero (by exact_mod_cast hj0) (by exact_mod_cast hk0.ne')
  have hrabs : 1 / (r.den : ℝ) ≤ |(r : ℝ)| := by
    have hnum : (1 : ℝ) ≤ |(r.num : ℝ)| := by
      have : r.num ≠ 0 := Rat.num_ne_zero.mpr hrne
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs this
    rw [Rat.cast_def, abs_div, Nat.abs_cast, div_le_div_iff₀ hden0 hden0]
    nlinarith
  have hr2a : |(r : ℝ)| ≤ 3 / 2 * |a| := by
    have := abs_sub_abs_le_abs_sub (r : ℝ) a
    rw [abs_sub_comm] at this
    linarith
  have hden2 : 2 ≤ r.den := by
    by_contra hlt
    have h1 : r.den = 1 := by have := r.den_pos; omega
    have : (1 : ℝ) ≤ |(r : ℝ)| := by
      have := hrabs; rw [h1] at this; simpa using this
    linarith
  exact ⟨r, hden2, by linarith, hdist2, by linarith⟩

/-- The constant of the right side of the rational Weyl estimate. -/
def csmp4CT (c : ℕ) (θ : ℝ) : ℝ :=
  2 * ((c + 2 : ℕ) : ℝ) + 6 * 2 ^ (c + 2) + 2 ^ (c + 1) * Real.sqrt (24 *
    (1 + ((c + 2 : ℕ) : ℝ) / (θ / (4 * ((c + 2 : ℕ) : ℝ) ^ 2))) ^ ((c + 1) ^ 2) *
      (3 * ((c + 2).factorial : ℝ) + 3))

/-- The two differencing terms. -/
theorem csmp4_weyl_T12 {c L B : ℕ} {θ y : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 8)
    (hL1 : (1 : ℝ) ≤ L) (hy : y = (L : ℝ) ^ (1 - θ)) (hBy : (B : ℝ) ≤ y) (hyB : y ≤ 2 * B) :
    ((c + 1 : ℕ) : ℝ) / B + vdError (c + 1) B L ≤
      (2 * ((c + 2 : ℕ) : ℝ) + 6 * 2 ^ (c + 2)) * (L : ℝ) ^ (-θ) := by
  have hL0 : (0 : ℝ) < L := by linarith
  have hy0 : 0 < y := by rw [hy]; positivity
  have hB0 : (0 : ℝ) < B := by linarith
  have hu : y / L = (L : ℝ) ^ (-θ) := by
    rw [hy, Real.rpow_sub hL0, Real.rpow_one, Real.rpow_neg hL0.le]; field_simp
  have hyinv : 1 / y ≤ (L : ℝ) ^ (-θ) := by
    rw [hy, one_div, ← Real.rpow_neg hL0.le]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hBinv : 1 / (B : ℝ) ≤ 2 / y := by
    rw [div_le_div_iff₀ hB0 hy0]; linarith
  have h1 : ((c + 1 : ℕ) : ℝ) / B ≤ 2 * ((c + 2 : ℕ) : ℝ) * (L : ℝ) ^ (-θ) := by
    have hc : ((c + 1 : ℕ) : ℝ) ≤ ((c + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : c + 1 ≤ c + 2)
    calc ((c + 1 : ℕ) : ℝ) / B = ((c + 1 : ℕ) : ℝ) * (1 / B) := by ring
      _ ≤ ((c + 2 : ℕ) : ℝ) * (2 * (1 / y)) := by
          refine mul_le_mul hc ?_ (by positivity) (by positivity)
          rw [mul_one_div]; exact hBinv
      _ ≤ ((c + 2 : ℕ) : ℝ) * (2 * (L : ℝ) ^ (-θ)) := by gcongr
      _ = 2 * ((c + 2 : ℕ) : ℝ) * (L : ℝ) ^ (-θ) := by ring
  have h2 : vdError (c + 1) B L ≤ 6 * 2 ^ (c + 2) * (L : ℝ) ^ (-θ) := by
    unfold vdError
    have h3 : (2 : ℝ) ^ (c + 1) - 1 ≤ 2 ^ (c + 2) := by
      have : (2 : ℝ) ^ (c + 1) ≤ 2 ^ (c + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have h4 : (0 : ℝ) ≤ 2 ^ (c + 1) - 1 := by
      have : (1 : ℝ) ≤ 2 ^ (c + 1) := one_le_pow₀ (by norm_num)
      linarith
    rw [← hu]
    calc 6 * ((2 : ℝ) ^ (c + 1) - 1) * B / L = 6 * ((2 ^ (c + 1) - 1) * (B / L)) := by ring
      _ ≤ 6 * (2 ^ (c + 2) * (y / L)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul h3 ?_ (by positivity) (by positivity))
            (by norm_num)
          exact div_le_div_of_nonneg_right hBy hL0.le
      _ = 6 * 2 ^ (c + 2) * (y / L) := by ring
  linarith

/-- The logarithmic factor of the budget. -/
theorem csmp4_weyl_log {c L B den : ℕ} {θ y : ℝ} (hθ0 : 0 < θ) (hL1 : (1 : ℝ) ≤ L)
    (hB1 : 1 ≤ B) (hBL : (B : ℝ) ≤ L) (hyL : y ≤ L) (hy0 : 0 ≤ y) (hden1 : 1 ≤ den)
    (hden : (den : ℝ) ≤ (B : ℝ) ^ (c + 1) * y) :
    (1 + Real.log ((B ^ (c + 1) : ℕ) : ℝ)) ^ ((c + 1) ^ 2 - 1) * (1 + Real.log (den : ℝ)) ≤
      (1 + ((c + 2 : ℕ) : ℝ) / (θ / (4 * ((c + 2 : ℕ) : ℝ) ^ 2))) ^ ((c + 1) ^ 2) *
        (L : ℝ) ^ (θ / 4) := by
  set s : ℕ := c + 2 with hs
  have hsr : (s : ℝ) = c + 2 := by rw [hs]; push_cast; ring
  have hs1 : (1 : ℝ) ≤ s := by rw [hsr]; linarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
  set δ : ℝ := θ / (4 * (s : ℝ) ^ 2) with hδ
  have hδ0 : 0 < δ := by positivity
  have hL0 : (0 : ℝ) < L := by linarith
  set Λ : ℝ := (1 + s / δ) * (L : ℝ) ^ δ with hΛ
  have hlogL : ∀ z : ℝ, 1 ≤ z → z ≤ (L : ℝ) ^ s → 1 + Real.log z ≤ Λ := by
    intro z hz1 hzL
    have h1 : Real.log z ≤ s * Real.log L := by
      rw [← Real.log_pow]; exact Real.log_le_log (by linarith) hzL
    have h2 := csmp4_log_le hL1 hδ0 s
    linarith
  have hB0 : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have hBpow : (((B ^ (c + 1) : ℕ) : ℝ)) ≤ (L : ℝ) ^ s := by
    push_cast
    calc (B : ℝ) ^ (c + 1) ≤ (L : ℝ) ^ (c + 1) := pow_le_pow_left₀ (by linarith) hBL _
      _ ≤ (L : ℝ) ^ s := pow_le_pow_right₀ hL1 (by omega)
  have hBpow1 : (1 : ℝ) ≤ ((B ^ (c + 1) : ℕ) : ℝ) := by
    push_cast; exact one_le_pow₀ hB0
  have hdenL : (den : ℝ) ≤ (L : ℝ) ^ s := by
    refine hden.trans ?_
    calc (B : ℝ) ^ (c + 1) * y ≤ (L : ℝ) ^ (c + 1) * L :=
          mul_le_mul (pow_le_pow_left₀ (by linarith) hBL _) hyL hy0 (by positivity)
      _ = (L : ℝ) ^ s := by rw [hs, ← pow_succ]
  have hden1' : (1 : ℝ) ≤ den := by exact_mod_cast hden1
  have hlog1 := hlogL _ hBpow1 hBpow
  have hlog2 := hlogL _ hden1' hdenL
  have hpos1 : 0 ≤ 1 + Real.log ((B ^ (c + 1) : ℕ) : ℝ) := by
    have := Real.log_nonneg hBpow1; linarith
  have hpos2 : 0 ≤ 1 + Real.log (den : ℝ) := by
    have := Real.log_nonneg hden1'; linarith
  have hΛ0 : 0 ≤ Λ := by positivity
  calc (1 + Real.log ((B ^ (c + 1) : ℕ) : ℝ)) ^ ((c + 1) ^ 2 - 1) * (1 + Real.log (den : ℝ))
      ≤ Λ ^ ((c + 1) ^ 2 - 1) * Λ :=
        mul_le_mul (pow_le_pow_left₀ hpos1 hlog1 _) hlog2 hpos2 (by positivity)
    _ = Λ ^ ((c + 1) ^ 2) := by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))]
    _ = (1 + s / δ) ^ ((c + 1) ^ 2) * (L : ℝ) ^ (δ * (((c + 1) ^ 2 : ℕ) : ℝ)) := by
        rw [hΛ, mul_pow, Real.rpow_mul hL0.le, Real.rpow_natCast]
    _ ≤ (1 + s / δ) ^ ((c + 1) ^ 2) * (L : ℝ) ^ (θ / 4) := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 ?_)
          (by positivity)
        rw [hδ]
        have h1 : (((c + 1) ^ 2 : ℕ) : ℝ) ≤ (s : ℝ) ^ 2 := by
          rw [hsr]; push_cast; nlinarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith

/-- The fractional factor of the budget. -/
theorem csmp4_weyl_frac {c L B den : ℕ} {θ η y : ℝ} (hθ0 : 0 < θ) (hθη : θ ≤ η)
    (hθ1 : θ ≤ 1 / 8) (hL1 : (1 : ℝ) ≤ L) (hy : y = (L : ℝ) ^ (1 - θ)) (hB1 : 1 ≤ B)
    (hyB : y ≤ 2 * B) (hden1 : 1 ≤ den) (hden : (den : ℝ) ≤ (B : ℝ) ^ (c + 1) * y)
    (hdena : 1 / (den : ℝ) ≤ 2 * (L : ℝ) ^ (-η)) :
    ((((c + 2).factorial * 1 : ℕ) : ℝ) / den + (((c + 2).factorial * 1 : ℕ) : ℝ) / L +
      (((B ^ (c + 1) : ℕ) : ℝ))⁻¹ + (den : ℝ) / (((B ^ (c + 1) : ℕ) : ℝ) * L)) ≤
      (3 * ((c + 2).factorial : ℝ) + 3) * (L : ℝ) ^ (-θ) := by
  have hL0 : (0 : ℝ) < L := by linarith
  have hy0 : 0 < y := by rw [hy]; positivity
  have hB0 : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have hden0 : (0 : ℝ) < den := by exact_mod_cast hden1
  set F : ℝ := ((c + 2).factorial : ℝ) with hF
  have hF0 : 0 ≤ F := Nat.cast_nonneg _
  set u : ℝ := (L : ℝ) ^ (-θ) with hu
  have hyu : y / L = u := by
    rw [hy, hu, Real.rpow_sub hL0, Real.rpow_one, Real.rpow_neg hL0.le]; field_simp
  have hyinv : 1 / y ≤ u := by
    rw [hy, hu, one_div, ← Real.rpow_neg hL0.le]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hLinv : 1 / (L : ℝ) ≤ u := by
    rw [hu, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hLη : (L : ℝ) ^ (-η) ≤ u := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have h1 : (((c + 2).factorial * 1 : ℕ) : ℝ) / den ≤ 2 * F * u := by
    rw [mul_one, div_eq_mul_one_div, ← hF]
    calc F * (1 / den) ≤ F * (2 * (L : ℝ) ^ (-η)) := mul_le_mul_of_nonneg_left hdena hF0
      _ ≤ F * (2 * u) := by gcongr
      _ = 2 * F * u := by ring
  have h2 : (((c + 2).factorial * 1 : ℕ) : ℝ) / L ≤ F * u := by
    rw [mul_one, div_eq_mul_one_div, ← hF]
    exact mul_le_mul_of_nonneg_left hLinv hF0
  have h3 : (((B ^ (c + 1) : ℕ) : ℝ))⁻¹ ≤ 2 * u := by
    push_cast
    have hBB : (B : ℝ) ≤ (B : ℝ) ^ (c + 1) := le_self_pow₀ hB0 (by omega)
    have hBinv : ((B : ℝ) ^ (c + 1))⁻¹ ≤ 1 / B := by
      rw [one_div]; exact inv_anti₀ (by linarith) hBB
    have hB2 : 1 / (B : ℝ) ≤ 2 / y := by
      rw [div_le_div_iff₀ (by linarith) hy0]; linarith
    have : 2 / y ≤ 2 * u := by rw [div_eq_mul_one_div]; gcongr
    linarith
  have h4 : (den : ℝ) / (((B ^ (c + 1) : ℕ) : ℝ) * L) ≤ u := by
    push_cast
    rw [← hyu, div_le_div_iff₀ (by positivity) hL0]
    calc (den : ℝ) * L ≤ (B : ℝ) ^ (c + 1) * y * L := mul_le_mul_of_nonneg_right hden hL0.le
      _ = y * ((B : ℝ) ^ (c + 1) * L) := by ring
  have hu0 : 0 ≤ u := by positivity
  nlinarith

set_option maxHeartbeats 1000000 in
/-- Degree `s ≥ 2`: Dirichlet approximation and the rational Weyl estimate. -/
theorem csmp4_weyl_two {s : ℕ} (hs : 2 ≤ s) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ L₀ : ℝ, ∀ L : ℕ, L₀ ≤ L → ∀ (A : ℤ) (φ : ℝ[X]), φ.natDegree ≤ s →
      (L : ℝ) ^ (η - s) ≤ |φ.coeff s| → |φ.coeff s| ≤ (L : ℝ) ^ (-η) →
      ‖intervalMean A L (fun y => e (φ.eval (y : ℝ)))‖ ^ (2 ^ (s - 1)) ≤
        (L : ℝ) ^ (-(η / (16 * s))) := by
  obtain ⟨c, rfl⟩ : ∃ c, s = c + 2 := ⟨s - 2, by omega⟩
  have hsr : ((c + 2 : ℕ) : ℝ) = (c : ℝ) + 2 := by push_cast; ring
  have hs0 : (2 : ℝ) ≤ ((c + 2 : ℕ) : ℝ) := by rw [hsr]; linarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
  set θ : ℝ := η / (4 * ((c + 2 : ℕ) : ℝ)) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθη : θ ≤ η / 8 := by
    rw [hθ, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hθ1 : θ ≤ 1 / 8 := by linarith
  have hsθ : ((c + 2 : ℕ) : ℝ) * θ = η / 4 := by rw [hθ]; field_simp
  have ev := (eventually_ge_atTop (1 : ℝ)).and <|
    (csamp_ev_mul_le 8 (p := 0) (q := 1 - θ) (by linarith)).and <|
    (csamp_ev_mul_le (2 ^ (c + 2)) (p := ((c + 2 : ℕ) : ℝ) - η)
      (q := ((c + 2 : ℕ) : ℝ) - ((c + 2 : ℕ) : ℝ) * θ) (by rw [hsθ]; linarith)).and <|
    (csamp_ev_mul_le 4 (p := -η) (q := 0) (by linarith)).and
    (csamp_ev_mul_le (csmp4CT c θ) (p := -(3 * θ / 8)) (q := -(θ / 4)) (by linarith))
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp ev
  refine ⟨L₀, fun L hL A φ hφ hlo hhi => ?_⟩
  obtain ⟨hL1, e1, e2, e3, e4⟩ := hL₀ (L : ℝ) hL
  clear hL₀ ev
  have hLr0 : (0 : ℝ) < L := by linarith
  have hLpos : 0 < L := Nat.cast_pos.mp hLr0
  rw [Real.rpow_zero, mul_one] at e1
  rw [Real.rpow_zero] at e3
  set a : ℝ := φ.coeff (c + 2) with ha
  have ha0 : 0 < |a| := lt_of_lt_of_le (Real.rpow_pos_of_pos hLr0 _) hlo
  have hLη0 : 0 < (L : ℝ) ^ (-η) := Real.rpow_pos_of_pos hLr0 _
  have ha_half : |a| < 1 / 2 := by linarith
  -- the differencing range
  set y : ℝ := (L : ℝ) ^ (1 - θ) with hy
  set B : ℕ := ⌊y⌋₊ with hB
  have hBy : (B : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hB4 : (4 : ℝ) ≤ B := by
    have h := Nat.le_floor (show ((4 : ℕ) : ℝ) ≤ y by norm_num; linarith)
    rw [← hB] at h; exact_mod_cast h
  have hyB : y ≤ 2 * B := by
    have := Nat.lt_floor_add_one y
    rw [← hB] at this
    linarith
  have hB2 : 2 ≤ B := by exact_mod_cast (by linarith : (2 : ℝ) ≤ B)
  have hyL : y ≤ L := by
    rw [hy]
    calc (L : ℝ) ^ (1 - θ) ≤ (L : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      _ = L := Real.rpow_one _
  -- the Dirichlet bound
  set QD : ℕ := ⌊(B : ℝ) ^ (c + 1) * y⌋₊ with hQD
  have hQDle : (QD : ℝ) ≤ (B : ℝ) ^ (c + 1) * y := Nat.floor_le (by positivity)
  have hQD1 : (B : ℝ) ^ (c + 1) * y < QD + 1 := by rw [hQD]; exact Nat.lt_floor_add_one _
  have hQDpos : 0 < QD := by
    have : (1 : ℝ) ≤ (B : ℝ) ^ (c + 1) * y := by
      have : (1 : ℝ) ≤ (B : ℝ) ^ (c + 1) := one_le_pow₀ (by linarith)
      nlinarith
    exact Nat.floor_pos.mpr this
  have hQDbig : 2 * (L : ℝ) ^ (((c + 2 : ℕ) : ℝ) - η) < QD + 1 := by
    have h1 : (y / 2) ^ (c + 1) * y ≤ (B : ℝ) ^ (c + 1) * y :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) _) (by linarith)
    have h2 : (y / 2) ^ (c + 1) * y =
        (2 ^ (c + 1))⁻¹ * (L : ℝ) ^ (((c + 2 : ℕ) : ℝ) - ((c + 2 : ℕ) : ℝ) * θ) := by
      rw [div_pow, hy, ← Real.rpow_natCast, ← Real.rpow_mul hLr0.le]
      rw [div_mul_eq_mul_div, ← Real.rpow_add hLr0]
      have : (1 - θ) * ((c + 1 : ℕ) : ℝ) + (1 - θ) =
          ((c + 2 : ℕ) : ℝ) - ((c + 2 : ℕ) : ℝ) * θ := by
        push_cast; ring
      rw [this]; field_simp
    have h3 : (2 : ℝ) ^ (c + 2) = 2 * 2 ^ (c + 1) := by rw [pow_succ]; ring
    rw [h3] at e2
    have h4 : 2 * (L : ℝ) ^ (((c + 2 : ℕ) : ℝ) - η) ≤
        (2 ^ (c + 1))⁻¹ * (L : ℝ) ^ (((c + 2 : ℕ) : ℝ) - ((c + 2 : ℕ) : ℝ) * θ) := by
      rw [le_inv_mul_iff₀ (by positivity)]; linarith
    linarith
  have hainv : 1 / |a| ≤ (L : ℝ) ^ (((c + 2 : ℕ) : ℝ) - η) := by
    rw [div_le_iff₀ ha0]
    have h1 : (L : ℝ) ^ (((c + 2 : ℕ) : ℝ) - η) * (L : ℝ) ^ (η - ((c + 2 : ℕ) : ℝ)) = 1 := by
      rw [← Real.rpow_add hLr0]; simp
    have h2 := mul_le_mul_of_nonneg_left hlo
      (Real.rpow_nonneg hLr0.le (((c + 2 : ℕ) : ℝ) - η))
    linarith
  have hbig : 2 / |a| < QD + 1 := by
    have : 2 / |a| = 2 * (1 / |a|) := by ring
    rw [this]; linarith
  obtain ⟨r, hden2, hdenQ, hdist2, hdena⟩ := csmp4_dirichlet hQDpos ha0 ha_half hbig
  -- the rational Weyl estimate
  have hcoef : φ.coeff (c + 2) = a * ((1 : ℕ) : ℝ) := by rw [ha]; simp
  have hW := interval_weyl_rational_window r hden2 a hdist2 B c 1 L hB2 le_rfl hLpos φ hφ
    hcoef A
  rw [show c + 2 - 1 = c + 1 by omega]
  refine hW.trans ?_
  have hden1 : 1 ≤ r.den := r.den_pos
  have hdenB : (r.den : ℝ) ≤ (B : ℝ) ^ (c + 1) * y := hdenQ.trans hQDle
  have hdena' : 1 / (r.den : ℝ) ≤ 2 * (L : ℝ) ^ (-η) := by linarith
  have hT := csmp4_weyl_T12 (c := c) hθ0 hθ1 hL1 hy hBy hyB
  have hlog := csmp4_weyl_log (c := c) hθ0 hL1 (by omega : 1 ≤ B) (hBy.trans hyL) hyL
    (by linarith) hden1 hdenB
  have hfr := csmp4_weyl_frac (c := c) hθ0 (by linarith) hθ1 hL1 hy (by omega : 1 ≤ B) hyB
    hden1 hdenB hdena'
  set CΛ : ℝ := (1 + ((c + 2 : ℕ) : ℝ) / (θ / (4 * ((c + 2 : ℕ) : ℝ) ^ 2))) ^ ((c + 1) ^ 2)
    with hCΛ
  have hCΛ0 : 0 ≤ CΛ := by positivity
  set CB : ℝ := 24 * CΛ * (3 * ((c + 2).factorial : ℝ) + 3) with hCB
  have hbud : rationalProductGridBudget r.den ((c + 2).factorial * 1) (B ^ (c + 1)) (c + 1)
      (L : ℝ) ≤ CB * (L : ℝ) ^ (-(3 * θ / 4)) := by
    unfold rationalProductGridBudget
    have hfpos : 0 ≤ ((((c + 2).factorial * 1 : ℕ) : ℝ) / r.den +
        (((c + 2).factorial * 1 : ℕ) : ℝ) / (L : ℝ) +
        (((B ^ (c + 1) : ℕ) : ℝ))⁻¹ + (r.den : ℝ) / (((B ^ (c + 1) : ℕ) : ℝ) * (L : ℝ))) := by
      positivity
    have hlpos : 0 ≤ (1 + Real.log ((B ^ (c + 1) : ℕ) : ℝ)) ^ ((c + 1) ^ 2 - 1) *
        (1 + Real.log (r.den : ℝ)) := by
      have h1 := Real.log_nonneg (show (1 : ℝ) ≤ ((B ^ (c + 1) : ℕ) : ℝ) by
        push_cast; exact one_le_pow₀ (by linarith))
      have h2 := Real.log_nonneg (show (1 : ℝ) ≤ (r.den : ℝ) by exact_mod_cast hden1)
      positivity
    have e : ∀ x y z : ℝ, 24 * x * y * z = 24 * ((x * y) * z) := fun x y z => by ring
    rw [e]
    calc _ ≤ 24 * ((CΛ * (L : ℝ) ^ (θ / 4)) *
          ((3 * ((c + 2).factorial : ℝ) + 3) * (L : ℝ) ^ (-θ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hlog hfr hfpos (by positivity)) (by norm_num)
      _ = CB * ((L : ℝ) ^ (θ / 4) * (L : ℝ) ^ (-θ)) := by rw [hCB]; ring
      _ = CB * (L : ℝ) ^ (-(3 * θ / 4)) := by rw [← Real.rpow_add hLr0]; ring_nf
  have hsq : Real.sqrt (rationalProductGridBudget r.den ((c + 2).factorial * 1) (B ^ (c + 1))
      (c + 1) (L : ℝ)) ≤ Real.sqrt CB * (L : ℝ) ^ (-(3 * θ / 8)) := by
    refine (Real.sqrt_le_sqrt hbud).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hLr0.le]
    ring_nf
  have hu38 : (L : ℝ) ^ (-θ) ≤ (L : ℝ) ^ (-(3 * θ / 8)) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hT' := hT.trans (mul_le_mul_of_nonneg_left hu38 (by positivity))
  have hfin : ((c + 1 : ℕ) : ℝ) / B + vdError (c + 1) B L + (2 : ℝ) ^ (c + 1) *
      Real.sqrt (rationalProductGridBudget r.den ((c + 2).factorial * 1) (B ^ (c + 1))
        (c + 1) (L : ℝ)) ≤ csmp4CT c θ * (L : ℝ) ^ (-(3 * θ / 8)) := by
    have h2 : (2 : ℝ) ^ (c + 1) * Real.sqrt (rationalProductGridBudget r.den
        ((c + 2).factorial * 1) (B ^ (c + 1)) (c + 1) (L : ℝ)) ≤
        2 ^ (c + 1) * (Real.sqrt CB * (L : ℝ) ^ (-(3 * θ / 8))) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have : csmp4CT c θ * (L : ℝ) ^ (-(3 * θ / 8)) =
        (2 * ((c + 2 : ℕ) : ℝ) + 6 * 2 ^ (c + 2)) * (L : ℝ) ^ (-(3 * θ / 8)) +
          2 ^ (c + 1) * (Real.sqrt CB * (L : ℝ) ^ (-(3 * θ / 8))) := by
      rw [csmp4CT, hCB, hCΛ]; ring
    rw [this]
    linarith
  refine hfin.trans (e4.trans (le_of_eq ?_))
  congr 1
  rw [hθ]; ring

/-- Paper: c:arithmetic-sampling. Power saving for interval means of polynomial phases with
an intermediate leading coefficient `L^{η−s} ≤ |a| ≤ L^{−η}`. -/
theorem csmp4_weyl_mid {s : ℕ} (hs : 1 ≤ s) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ κ L₀ : ℝ, 0 < κ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ (A : ℤ) (φ : ℝ[X]), φ.natDegree ≤ s →
      (L : ℝ) ^ (η - s) ≤ |φ.coeff s| → |φ.coeff s| ≤ (L : ℝ) ^ (-η) →
      ‖intervalMean A L (fun y => e (φ.eval (y : ℝ)))‖ ≤ (L : ℝ) ^ (-κ) := by
  rcases Nat.lt_or_ge s 2 with hs2 | hs2
  · obtain rfl : s = 1 := by omega
    have ev := (eventually_ge_atTop (1 : ℝ)).and
      (csamp_ev_mul_le 4 (p := -η) (q := 0) (by linarith))
    obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp ev
    refine ⟨η, L₀, hη, fun L hL A φ hφ hlo hhi => ?_⟩
    obtain ⟨hL1, e1⟩ := hL₀ (L : ℝ) hL
    rw [Real.rpow_zero] at e1
    have hLpos : 0 < L := by exact_mod_cast (by linarith : (0 : ℝ) < L)
    have h := csmp4_weyl_one hLpos A φ hφ (η := η) (by simpa using hlo) (by
      have : 0 < (L : ℝ) ^ (-η) := Real.rpow_pos_of_pos (by linarith) _
      linarith)
    have : 0 ≤ (L : ℝ) ^ (-η) := Real.rpow_nonneg (by linarith) _
    linarith
  · obtain ⟨L₀, hL₀⟩ := csmp4_weyl_two hs2 hη hη1
    have hpos : (0 : ℝ) < 2 ^ (s - 1) := by positivity
    refine ⟨η / (16 * s) / 2 ^ (s - 1), max L₀ 1, by positivity, fun L hL A φ hφ hlo hhi => ?_⟩
    have h := hL₀ L (le_trans (le_max_left _ _) hL) A φ hφ hlo hhi
    have hL1 : (1 : ℝ) ≤ L := le_trans (le_max_right _ _) hL
    have hn : (2 ^ (s - 1) : ℕ) ≠ 0 := by positivity
    have hm0 := norm_nonneg (intervalMean A L (fun y => e (φ.eval (y : ℝ))))
    have h2 := Real.rpow_le_rpow (by positivity) h (by positivity : (0 : ℝ) ≤ ((2 ^ (s - 1) : ℕ) : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast hm0 hn, ← Real.rpow_mul (by linarith)] at h2
    refine h2.trans (le_of_eq ?_)
    congr 1
    push_cast
    field_simp

end GelfondSarnak.PisotNumeration
