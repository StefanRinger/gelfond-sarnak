import GelfondSarnak.PisotNumeration.CTermMarkProd
import GelfondSarnak.Differencing.Weyl
import GelfondSarnak.Differencing.Linear

/-!
# Weyl sums with a small leading coefficient

Paper, Lemma `c:marker-failure` (proof): the joint frequencies of the trials at the levels
`h ≍ A₃w` are tiny, `|λ| ≍ β^{−h}`, but not too tiny, `|λ| ≥ X^{−1/2}`.  For a real
polynomial `Q` of degree at most `s` with leading coefficient `α`,
`X^{−1/2} ≤ |α| ≤ 1/(4 s!)`, Weyl differencing (`interval_weyl`, with the differencing
range `B ≍ |α|^{−1/(s−1)}`) gives

`|L^{−1} ∑_{A ≤ n < A + L} e(Q(n))| ≤ C(|α|^κ + L^{−κ})`, `κ = 1/(s2^s)`,

and in degree one the geometric bound.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset Polynomial

theorem cterm_circleNorm_of_abs_lt {y : ℝ} (hy : |y| < 1 / 2) : circleNorm y = |y| := by
  rw [circleNorm_eq_abs_sub_round]
  have : round y = 0 := by
    rw [round_eq_zero_iff]
    rw [abs_lt] at hy
    exact ⟨by linarith, hy.2⟩
  rw [this, Int.cast_zero, sub_zero]

/-- `(u + v)^r ≤ 2(u^r + v^r)` for `0 ≤ r ≤ 1`. -/
theorem cterm_rpow_add_le {u v r : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (u + v) ^ r ≤ 2 * (u ^ r + v ^ r) := by
  have h2 : (2 : ℝ) ^ r ≤ 2 := by
    calc (2 : ℝ) ^ r ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hr1
      _ = 2 := Real.rpow_one 2
  have hur := Real.rpow_nonneg hu r
  have hvr := Real.rpow_nonneg hv r
  rcases le_total u v with h | h
  · calc (u + v) ^ r ≤ (2 * v) ^ r := Real.rpow_le_rpow (by positivity) (by linarith) hr0
      _ = 2 ^ r * v ^ r := Real.mul_rpow (by norm_num) hv
      _ ≤ 2 * v ^ r := mul_le_mul_of_nonneg_right h2 hvr
      _ ≤ 2 * (u ^ r + v ^ r) := by linarith
  · calc (u + v) ^ r ≤ (2 * u) ^ r := Real.rpow_le_rpow (by positivity) (by linarith) hr0
      _ = 2 ^ r * u ^ r := Real.mul_rpow (by norm_num) hu
      _ ≤ 2 * u ^ r := mul_le_mul_of_nonneg_right h2 hur
      _ ≤ 2 * (u ^ r + v ^ r) := by linarith

/-- The exponent `κ = 1/(s2^s)`. -/
def ctermKappa (s : ℕ) : ℝ := 1 / ((s : ℝ) * 2 ^ s)

theorem cterm_kappa_pos {s : ℕ} (hs : 1 ≤ s) : 0 < ctermKappa s := by
  unfold ctermKappa
  have : (1 : ℝ) ≤ s := by exact_mod_cast hs
  positivity

theorem cterm_kappa_le_half {s : ℕ} (hs : 1 ≤ s) : ctermKappa s ≤ 1 / 2 := by
  unfold ctermKappa
  have h1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h2 : (2 : ℝ) ≤ 2 ^ s := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) hs
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- Degree one. -/
theorem cterm_weyl_small_one {L : ℕ} (hL : 0 < L) (A : ℤ) (Q : ℝ[X]) (hQ : Q.natDegree ≤ 1)
    (hlo : (L : ℝ) ^ (-(1 / 2 : ℝ)) ≤ |Q.coeff 1|) (hhi : |Q.coeff 1| < 1 / 2) :
    ‖intervalMean A L (fun y => e (Q.eval (y : ℝ)))‖ ≤ (L : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hfun : (fun y : ℤ => e (Q.eval (y : ℝ))) = fun y : ℤ => e (Q.coeff 1 * y + Q.coeff 0) := by
    funext y
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hQ]
    simp
  rw [hfun]
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hpos : 0 < (L : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hLr _
  refine (norm_intervalMean_linear_le_of_lower hL A _ _ _ hpos
    (by rw [cterm_circleNorm_of_abs_lt hhi]; exact hlo)).trans ?_
  have hsq : (L : ℝ) ^ (-(1 / 2 : ℝ)) * (L : ℝ) ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hLr]; norm_num
  have hsq2 : (L : ℝ) ^ (1 / 2 : ℝ) * (L : ℝ) ^ (1 / 2 : ℝ) = L := by
    rw [← Real.rpow_add hLr]; norm_num
  have h1 : (1 : ℝ) ≤ (L : ℝ) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hL) (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  have : (L : ℝ) ^ (-(1 / 2 : ℝ)) * (2 * L * (L : ℝ) ^ (-(1 / 2 : ℝ))) =
      2 * ((L : ℝ) ^ (-(1 / 2 : ℝ)) * (L : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
    linear_combination (-(2 : ℝ) * ((L : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2) * hsq2
  rw [this, hsq]; norm_num

theorem cterm_half_facts {L : ℕ} (hL : 0 < L) {a : ℝ} (hlo : (L : ℝ) ^ (-(1 / 2 : ℝ)) ≤ a) :
    0 < a ∧ 1 / a ≤ (L : ℝ) ^ (1 / 2 : ℝ) ∧ (L : ℝ) ^ (1 / 2 : ℝ) / L = (L : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hpos : 0 < (L : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hLr _
  have ha : 0 < a := hpos.trans_le hlo
  refine ⟨ha, ?_, ?_⟩
  · rw [div_le_iff₀ ha]
    have hsq : (L : ℝ) ^ (-(1 / 2 : ℝ)) * (L : ℝ) ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hLr]; norm_num
    have h0 : 0 ≤ (L : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hLr.le _
    nlinarith
  · rw [div_eq_iff hLr.ne', ← Real.rpow_add_one hLr.ne']; norm_num

/-- Degree `s ≥ 2`: Weyl differencing with the range `B ≍ |α|^{−1/(s−1)}`. -/
theorem cterm_weyl_small_two {s : ℕ} (hs : 2 ≤ s) {L : ℕ} (hL : 0 < L) (A : ℤ) (Q : ℝ[X])
    (hQ : Q.natDegree ≤ s) (hlo : (L : ℝ) ^ (-(1 / 2 : ℝ)) ≤ |Q.coeff s|)
    (hhi : |Q.coeff s| ≤ 1 / (4 * s.factorial)) :
    ‖intervalMean A L (fun y => e (Q.eval (y : ℝ)))‖ ^ (2 ^ (s - 1)) ≤
      (8 * s * s.factorial) * |Q.coeff s| ^ (1 / (s : ℝ)) +
        (6 * 2 ^ s + 1) * (L : ℝ) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨ha, hainv, hLhalf⟩ := cterm_half_facts hL hlo
  obtain ⟨a, ha_def⟩ : ∃ a, a = |Q.coeff s| := ⟨_, rfl⟩
  rw [← ha_def] at ha hainv hhi ⊢
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = (s.factorial : ℝ) := ⟨_, rfl⟩
  have hF1 : 1 ≤ F := by rw [hF]; exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero s)
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = 4 * F * a := ⟨_, rfl⟩
  have hz0 : 0 < z := by rw [hz]; positivity
  have hz1 : z ≤ 1 := by
    rw [hz]
    have : a * (4 * F) ≤ 1 := by
      rw [← le_div_iff₀ (by positivity)]; simpa [hF, one_div, mul_comm] using hhi
    linarith
  have hs1 : (1 : ℝ) ≤ (s : ℝ) - 1 := by
    have : (2 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  have hsr : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = z ^ (-(1 / ((s : ℝ) - 1))) := ⟨_, rfl⟩
  have hy1 : 1 ≤ y := hy ▸ Real.one_le_rpow_of_pos_of_le_one_of_nonpos hz0 hz1
    (by have : 0 < 1 / ((s : ℝ) - 1) := by positivity
        linarith)
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = ⌊y⌋₊ := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := hB ▸ Nat.le_floor (by exact_mod_cast hy1)
  have hBy : (B : ℝ) ≤ y := hB ▸ Nat.floor_le (by linarith)
  have hyB : y ≤ 2 * B := by
    have h1 := Nat.lt_floor_add_one y
    have h2 : (1 : ℝ) ≤ B := by exact_mod_cast hB1
    rw [← hB] at h1
    linarith
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB1
  -- `B^{s−1} ≤ z^{−1}`
  have hypow : y ^ (s - 1) = z⁻¹ := by
    rw [hy, ← Real.rpow_mul_natCast hz0.le, hsr]
    rw [show -(1 / ((s : ℝ) - 1)) * ((s : ℝ) - 1) = -1 by field_simp]
    exact Real.rpow_neg_one z
  have hBpow : (B : ℝ) ^ (s - 1) ≤ z⁻¹ := by
    rw [← hypow]; exact pow_le_pow_left₀ hB0.le hBy _
  -- the separation
  have hgap : 0 < F * a := by positivity
  have hsep : ∀ h : Fin (s - 1) → ℕ, (∀ i, 1 ≤ h i ∧ h i ≤ B) →
      F * a ≤ circleNorm ((s.factorial : ℝ) * Q.coeff s * ∏ i, (h i : ℝ)) := by
    intro h hh
    have hp1 : 1 ≤ ∏ i, (h i : ℝ) := one_le_prod₀ fun i _ => by exact_mod_cast (hh i).1
    have hp2 : ∏ i, (h i : ℝ) ≤ (B : ℝ) ^ (s - 1) := by
      calc ∏ i, (h i : ℝ) ≤ ∏ _i : Fin (s - 1), (B : ℝ) :=
            prod_le_prod₀ (fun i _ => by positivity) fun i _ => by exact_mod_cast (hh i).2
        _ = (B : ℝ) ^ (s - 1) := by rw [prod_const, card_univ, Fintype.card_fin]
    have habs : |(s.factorial : ℝ) * Q.coeff s * ∏ i, (h i : ℝ)| = F * a * ∏ i, (h i : ℝ) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ s.factorial),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ ∏ i, (h i : ℝ)), hF, ha_def]
    have hsmall : F * a * ∏ i, (h i : ℝ) ≤ 1 / 4 := by
      calc F * a * ∏ i, (h i : ℝ) ≤ F * a * z⁻¹ :=
            mul_le_mul_of_nonneg_left (hp2.trans hBpow) hgap.le
        _ = 1 / 4 := by rw [hz]; field_simp
    rw [cterm_circleNorm_of_abs_lt (by rw [habs]; linarith), habs]
    nlinarith
  have hW := interval_weyl hs (by omega : 0 < B) hL Q hQ A (F * a) hgap hsep
  -- the three terms
  have hT1 : ((s - 1 : ℕ) : ℝ) / B ≤ 8 * s * s.factorial * a ^ (1 / (s : ℝ)) := by
    have h1y : 1 / y = z ^ (1 / ((s : ℝ) - 1)) := by
      rw [hy, Real.rpow_neg hz0.le, one_div, inv_inv]
    have h2 : z ^ (1 / ((s : ℝ) - 1)) ≤ z ^ (1 / (s : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hz0 hz1
        (one_div_le_one_div_of_le (by linarith) (by linarith))
    have h3 : z ^ (1 / (s : ℝ)) = (4 * F) ^ (1 / (s : ℝ)) * a ^ (1 / (s : ℝ)) :=
      hz ▸ Real.mul_rpow (by linarith) ha.le
    have h4 : (4 * F) ^ (1 / (s : ℝ)) ≤ 4 * F := by
      calc (4 * F) ^ (1 / (s : ℝ)) ≤ (4 * F) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith)
              (by rw [div_le_one (by linarith)]; linarith)
        _ = 4 * F := Real.rpow_one _
    have h5 : 1 / (B : ℝ) ≤ 2 / y := by
      rw [div_le_div_iff₀ hB0 (by linarith)]; linarith
    have ha' := Real.rpow_nonneg ha.le (1 / (s : ℝ))
    have h6 : 1 / (B : ℝ) ≤ 2 * (4 * F * a ^ (1 / (s : ℝ))) := by
      calc 1 / (B : ℝ) ≤ 2 / y := h5
        _ = 2 * (1 / y) := by ring
        _ ≤ 2 * (4 * F * a ^ (1 / (s : ℝ))) := by
          rw [h1y]
          have := mul_le_mul_of_nonneg_right h4 ha'
          nlinarith
    rw [hsr, div_eq_mul_one_div]
    have hs0 : (0 : ℝ) ≤ (s : ℝ) - 1 := by linarith
    calc ((s : ℝ) - 1) * (1 / (B : ℝ)) ≤ ((s : ℝ) - 1) * (2 * (4 * F * a ^ (1 / (s : ℝ)))) :=
          mul_le_mul_of_nonneg_left h6 hs0
      _ ≤ 8 * s * s.factorial * a ^ (1 / (s : ℝ)) := by
          rw [← hF]
          have : 0 ≤ F * a ^ (1 / (s : ℝ)) := by positivity
          nlinarith
  have hyL : y ≤ (L : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : y ≤ z⁻¹ := by
      rw [hy, ← Real.rpow_neg_one z]
      exact Real.rpow_le_rpow_of_exponent_ge hz0 hz1
        (by have : 1 / ((s : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
            linarith)
    have h2 : z⁻¹ ≤ 1 / a := by
      rw [hz, inv_eq_one_div, div_le_div_iff₀ (by positivity) ha]
      nlinarith
    linarith
  have hT2 : vdError (s - 1) B L ≤ 6 * 2 ^ s * (L : ℝ) ^ (-(1 / 2 : ℝ)) := by
    unfold vdError
    have h2 : (2 : ℝ) ^ (s - 1) - 1 ≤ 2 ^ s := by
      have : (2 : ℝ) ^ (s - 1) ≤ 2 ^ s := pow_le_pow_right₀ one_le_two (Nat.sub_le s 1)
      linarith
    have h3 : (B : ℝ) / L ≤ (L : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← hLhalf]; exact div_le_div_of_nonneg_right (hBy.trans hyL) hLr.le
    have h4 : (0 : ℝ) ≤ 2 ^ (s - 1) - 1 := by
      have : (1 : ℝ) ≤ 2 ^ (s - 1) := one_le_pow₀ one_le_two
      linarith
    calc 6 * ((2 : ℝ) ^ (s - 1) - 1) * B / L = 6 * ((2 : ℝ) ^ (s - 1) - 1) * (B / L) := by ring
      _ ≤ 6 * 2 ^ s * (L : ℝ) ^ (-(1 / 2 : ℝ)) := by
        have h5 : 0 ≤ (B : ℝ) / L := div_nonneg hB0.le hLr.le
        exact mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 6)) h3 h5
          (by positivity)
  have hT3 : 1 / (2 * L * (F * a)) ≤ (L : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← hLhalf]
    rw [div_le_div_iff₀ (by positivity) hLr]
    have : 1 ≤ a * (L : ℝ) ^ (1 / 2 : ℝ) := by
      rw [div_le_iff₀ ha] at hainv; linarith
    have e1 : (L : ℝ) ^ (1 / 2 : ℝ) * (2 * L * (F * a)) =
        2 * L * (F * (a * (L : ℝ) ^ (1 / 2 : ℝ))) := by ring
    have hFa : 1 ≤ F * (a * (L : ℝ) ^ (1 / 2 : ℝ)) := one_le_mul_of_one_le_of_one_le hF1 this
    rw [e1, one_mul]
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
    calc (L : ℝ) = 1 * L * 1 := by ring
      _ ≤ 2 * L * (F * (a * (L : ℝ) ^ (1 / 2 : ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_right one_le_two hLr.le) hFa zero_le_one
          (by positivity)
  calc ‖intervalMean A L (fun y => e (Q.eval (y : ℝ)))‖ ^ (2 ^ (s - 1)) ≤
      ((s - 1 : ℕ) : ℝ) / B + vdError (s - 1) B L + 1 / (2 * L * (F * a)) := hW
    _ ≤ _ := by linarith only [hT1, hT2, hT3]

/-- Taking the `n`-th root of `M^n ≤ K₀u + K₁v`. -/
theorem cterm_root_bound {M u v K0 K1 : ℝ} {n : ℕ} (hn : n ≠ 0) (hM : 0 ≤ M) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hK0 : 1 ≤ K0) (hK1 : 1 ≤ K1) (h : M ^ n ≤ K0 * u + K1 * v) :
    M ≤ 2 * (K0 * u ^ ((n : ℝ)⁻¹) + K1 * v ^ ((n : ℝ)⁻¹)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  have hr0 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  have hr1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn1
  have h1 : M = (M ^ n) ^ ((n : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hM hn).symm
  have h2 : (M ^ n) ^ ((n : ℝ)⁻¹) ≤ (K0 * u + K1 * v) ^ ((n : ℝ)⁻¹) :=
    Real.rpow_le_rpow (pow_nonneg hM n) h hr0
  have hK00 : 0 ≤ K0 := by linarith
  have hK10 : 0 ≤ K1 := by linarith
  have h3 : (K0 * u + K1 * v) ^ ((n : ℝ)⁻¹) ≤ 2 * ((K0 * u) ^ ((n : ℝ)⁻¹) + (K1 * v) ^ ((n : ℝ)⁻¹)) :=
    cterm_rpow_add_le (mul_nonneg hK00 hu) (mul_nonneg hK10 hv) hr0 hr1
  have hK : ∀ {K w : ℝ}, 1 ≤ K → 0 ≤ w → (K * w) ^ ((n : ℝ)⁻¹) ≤ K * w ^ ((n : ℝ)⁻¹) := by
    intro K w hK hw
    rw [Real.mul_rpow (by linarith) hw]
    have : K ^ ((n : ℝ)⁻¹) ≤ K := by
      calc K ^ ((n : ℝ)⁻¹) ≤ K ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hK hr1
        _ = K := Real.rpow_one K
    exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hw _)
  have h4 := hK hK0 hu
  have h5 := hK hK1 hv
  linarith

/-- The real polynomial of a rational polynomial. -/
def ctermPR (P : Polynomial ℚ) : ℝ[X] := P.map (algebraMap ℚ ℝ)

theorem cterm_PR_eval_nat (P : Polynomial ℚ) (n : ℕ) :
    (ctermPR P).eval (n : ℝ) = ((P.eval (n : ℚ) : ℚ) : ℝ) := by
  unfold ctermPR
  rw [Polynomial.eval_natCast_map]
  rfl

theorem cterm_PR_natDegree (P : Polynomial ℚ) : (ctermPR P).natDegree = P.natDegree :=
  natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective P

theorem cterm_PR_coeff (P : Polynomial ℚ) (i : ℕ) : (ctermPR P).coeff i = (P.coeff i : ℝ) := by
  unfold ctermPR; rw [coeff_map]; rfl

/-- Paper: c:marker-failure (proof). The Weyl bound for the phases `θ(P(n) + b)`, `n ≤ N`, with
`N^{−1/2} ≤ |θ| a_s ≤ 1/(4 s!)` (`a_s` the leading coefficient). -/
theorem cterm_phase_weyl (P : Polynomial ℚ) (hdeg : 1 ≤ P.natDegree) (hlc : 0 < P.leadingCoeff) :
    ∃ C1 : ℝ, 0 < C1 ∧ ∀ N : ℕ, 1 ≤ N → ∀ θ : ℝ,
      (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ |θ| * (P.leadingCoeff : ℝ) →
      |θ| * (P.leadingCoeff : ℝ) ≤ 1 / (4 * P.natDegree.factorial) → ∀ b : ℝ,
      ‖∑ n ∈ Icc 1 N, e (θ * ((ctermPR P).eval (n : ℝ) + b))‖ ≤
        C1 * N * (|θ| ^ ctermKappa P.natDegree + (N : ℝ) ^ (-ctermKappa P.natDegree)) := by
  obtain ⟨s, hs⟩ : ∃ s, s = P.natDegree := ⟨_, rfl⟩
  rw [← hs] at hdeg ⊢
  obtain ⟨lc, hlcd⟩ : ∃ lc : ℝ, lc = (P.leadingCoeff : ℝ) := ⟨_, rfl⟩
  rw [← hlcd]
  have hlc0 : 0 < lc := by rw [hlcd]; exact_mod_cast hlc
  have hκ0 := cterm_kappa_pos hdeg
  set κ := ctermKappa s with hκ
  set K0 : ℝ := 8 * s * s.factorial * lc ^ κ with hK0
  refine ⟨2 * (K0 + 6 * 2 ^ s + 1) + 1, by positivity, fun N hN θ hlo hhi b => ?_⟩
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  set Q : ℝ[X] := C θ * (ctermPR P + C b) with hQ
  have hQdeg : Q.natDegree ≤ s := by
    rw [hQ]
    refine (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (max_le ?_ ?_))
    · rw [cterm_PR_natDegree, hs]
    · rw [natDegree_C]; exact Nat.zero_le _
  have hQc : Q.coeff s = θ * lc := by
    rw [hQ, coeff_C_mul, coeff_add, coeff_C, cterm_PR_coeff, hlcd, Polynomial.leadingCoeff, ← hs]
    rw [if_neg (by omega), add_zero]
  have hsum : ∑ n ∈ Icc 1 N, e (θ * ((ctermPR P).eval (n : ℝ) + b)) =
      intervalSum (1 : ℤ) N (fun z => e (Q.eval (z : ℝ))) := by
    rw [intervalSum, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
      show N + 1 - 1 = N by omega]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hQ]
    simp only [eval_mul, eval_C, eval_add]
    push_cast
    ring_nf
  have hmean : ‖intervalSum (1 : ℤ) N (fun z => e (Q.eval (z : ℝ)))‖ =
      N * ‖intervalMean (1 : ℤ) N (fun z => e (Q.eval (z : ℝ)))‖ := by
    rw [intervalMean, norm_mul, norm_inv, Complex.norm_natCast, mul_inv_cancel_left₀ hN0.ne']
  rw [hsum, hmean]
  have habs : |Q.coeff s| = |θ| * lc := by rw [hQc, abs_mul, abs_of_pos hlc0]
  have hM0 := norm_nonneg (intervalMean (1 : ℤ) N (fun z => e (Q.eval (z : ℝ))))
  have hθκ : 0 ≤ |θ| ^ κ := Real.rpow_nonneg (abs_nonneg θ) κ
  have hNκ : 0 ≤ (N : ℝ) ^ (-κ) := Real.rpow_nonneg hN0.le _
  -- `N^{−1/2} ≤ N^{−κ}`
  have hhalf : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (N : ℝ) ^ (-κ) :=
    Real.rpow_le_rpow_of_exponent_le hNr (by linarith [cterm_kappa_le_half hdeg])
  have hmain : ‖intervalMean (1 : ℤ) N (fun z => e (Q.eval (z : ℝ)))‖ ≤
      2 * (K0 + 6 * 2 ^ s + 1) * (|θ| ^ κ + (N : ℝ) ^ (-κ)) := by
    rcases Nat.lt_or_ge s 2 with hs2 | hs2
    · have hs1 : s = 1 := by omega
      subst hs1
      have h1 := cterm_weyl_small_one (by omega : 0 < N) 1 Q hQdeg (by rw [habs]; exact hlo)
        (by rw [habs]; norm_num at hhi; linarith)
      have : (0 : ℝ) ≤ K0 := by positivity
      have h2 : (1 : ℝ) ≤ 2 * (K0 + 6 * 2 ^ 1 + 1) := by linarith
      nlinarith
    · have h1 := cterm_weyl_small_two hs2 (by omega : 0 < N) 1 Q hQdeg (by rw [habs]; exact hlo)
        (by rw [habs]; exact hhi)
      rw [habs] at h1
      have ha0 : 0 < |θ| * lc := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hlo
      have ha1 : |θ| * lc ≤ 1 := by
        refine hhi.trans ?_
        rw [div_le_one (by positivity)]
        have : (1 : ℝ) ≤ s.factorial := by
          exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero s)
        linarith
      have hK0' : (1 : ℝ) ≤ 8 * s * s.factorial := by
        have : (1 : ℝ) ≤ s.factorial := by
          exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero s)
        have : (2 : ℝ) ≤ s := by exact_mod_cast hs2
        nlinarith
      have hK1' : (1 : ℝ) ≤ 6 * 2 ^ s + 1 := by
        have : (0 : ℝ) ≤ 2 ^ s := by positivity
        linarith
      have hr := cterm_root_bound (pow_ne_zero (s - 1) two_ne_zero) hM0
        (Real.rpow_nonneg ha0.le (1 / (s : ℝ))) (Real.rpow_nonneg hN0.le _) hK0' hK1'
        (by exact_mod_cast h1)
      -- the exponents
      have hn : ((2 ^ (s - 1) : ℕ) : ℝ) = 2 ^ s / 2 := by
        push_cast
        rw [show s = s - 1 + 1 by omega, pow_succ]
        simp
      have hsr : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
      have hu : ((|θ| * lc) ^ (1 / (s : ℝ))) ^ (((2 ^ (s - 1) : ℕ) : ℝ)⁻¹) ≤ lc ^ κ * |θ| ^ κ := by
        rw [← Real.rpow_mul ha0.le, hn]
        have hexp : 1 / (s : ℝ) * (2 ^ s / 2)⁻¹ = 2 * κ := by
          rw [hκ, ctermKappa]; field_simp
        rw [hexp]
        calc (|θ| * lc) ^ (2 * κ) ≤ (|θ| * lc) ^ κ :=
              Real.rpow_le_rpow_of_exponent_ge ha0 ha1 (by linarith)
          _ = lc ^ κ * |θ| ^ κ := by rw [Real.mul_rpow (abs_nonneg θ) hlc0.le, mul_comm]
      have hv : ((N : ℝ) ^ (-(1 / 2 : ℝ))) ^ (((2 ^ (s - 1) : ℕ) : ℝ)⁻¹) ≤ (N : ℝ) ^ (-κ) := by
        rw [← Real.rpow_mul hN0.le, hn]
        refine Real.rpow_le_rpow_of_exponent_le hNr ?_
        have hexp : -(1 / 2 : ℝ) * (2 ^ s / 2)⁻¹ = -(1 / 2 ^ s) := by field_simp
        rw [hexp, neg_le_neg_iff, hκ, ctermKappa]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (1 : ℝ) ≤ s := by exact_mod_cast hdeg
        nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) s]
      have hlcκ : 0 ≤ lc ^ κ := Real.rpow_nonneg hlc0.le κ
      have e1 : 8 * s * s.factorial * (lc ^ κ * |θ| ^ κ) = K0 * |θ| ^ κ := by rw [hK0]; ring
      have h3 : ‖intervalMean (1 : ℤ) N (fun z => e (Q.eval (z : ℝ)))‖ ≤
          2 * (K0 * |θ| ^ κ + (6 * 2 ^ s + 1) * (N : ℝ) ^ (-κ)) := by
        refine hr.trans ?_
        have := mul_le_mul_of_nonneg_left hu (by linarith : (0 : ℝ) ≤ 8 * s * s.factorial)
        have := mul_le_mul_of_nonneg_left hv (by linarith : (0 : ℝ) ≤ 6 * 2 ^ s + 1)
        linarith
      have hK0p : 0 ≤ K0 := by positivity
      nlinarith
  calc (N : ℝ) * ‖intervalMean (1 : ℤ) N (fun z => e (Q.eval (z : ℝ)))‖ ≤
      N * (2 * (K0 + 6 * 2 ^ s + 1) * (|θ| ^ κ + (N : ℝ) ^ (-κ))) :=
        mul_le_mul_of_nonneg_left hmain hN0.le
    _ ≤ (2 * (K0 + 6 * 2 ^ s + 1) + 1) * N * (|θ| ^ κ + (N : ℝ) ^ (-κ)) := by
        have : 0 ≤ (N : ℝ) * (|θ| ^ κ + (N : ℝ) ^ (-κ)) := by positivity
        nlinarith

end GelfondSarnak.PisotNumeration
