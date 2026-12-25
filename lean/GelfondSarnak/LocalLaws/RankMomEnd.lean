import GelfondSarnak.LocalLaws.RankMomAsymp

/-!
# The final absorption in (cllt:pmom)

Paper, `appendices/pisot-laws.tex`, Section `cllt:pisot-inner`: "The `(h + μ_+L)^j`
selections and the factor `(⌊β⌋ + μ_+L)^j` cost `exp(O(t³))`, the masses `H^{O(j)}` cost
`exp(O(t⁷))`; both are absorbed by `H^{−c} = exp(−Ω(t⁵))` and `β^{−w}`, `exp(−c₁w) = exp(−Ω(t⁹))`."

`rmom_ev_final`: with `J = 2t² + 2`, for all `j ≤ J`,
`(L + 2)^j[(β + |μ|L + 1)^j(2 + 2j)CH^{−c} + (H^{A} + |μ|L)^j(H^{E₁}C₂e^{−c₂w} + C_iH^{E₂}β^{−w}/π)]
 ≤ C_m e^{−c_m t⁵}`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Filter Topology

/-- `x^j ≤ e^{Jy}` for `x ≥ 1`, `j ≤ J` and `log x ≤ y`. -/
theorem rmom_pow_le_exp {x : ℝ} (hx : 1 ≤ x) {j : ℕ} {J y : ℝ} (hj : (j : ℝ) ≤ J)
    (hy : Real.log x ≤ y) : x ^ j ≤ Real.exp (J * y) := by
  have hx0 : 0 < x := by linarith
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx
  have hJ : 0 ≤ J := le_trans (Nat.cast_nonneg j) hj
  calc x ^ j = Real.exp (j * Real.log x) := by
        rw [← Real.exp_log hx0, ← Real.exp_nat_mul, Real.log_exp]
    _ ≤ Real.exp (J * y) := by
        refine Real.exp_le_exp.2 ?_
        calc (j : ℝ) * Real.log x ≤ J * Real.log x := mul_le_mul_of_nonneg_right hj hl
          _ ≤ J * y := mul_le_mul_of_nonneg_left hy hJ

variable {β : ℝ} {s : ℕ}

/-- The mass terms: `(L + 2)^j(H^A + |μ|L)^j H^E K e^{−c w} ≤ K e^{−(c/2)t⁵}` for `j ≤ 2t² + 2`. -/
theorem rmom_ev_mass (hβ : 1 < β) (hs : 1 ≤ s) (μ : ℝ) (Ar E : ℕ) {K c : ℝ} (hK : 0 ≤ K)
    (hc : 0 < c) :
    ∀ᶠ X : ℝ in atTop, ∀ j : ℕ, (j : ℝ) ≤ 2 * innerT β s X ^ 2 + 2 →
      (plawL β s X + 2) ^ j * (innerH β s X ^ Ar + |μ| * plawL β s X) ^ j *
          (innerH β s X ^ E * (K * Real.exp (-c * innerW β s X))) ≤
        K * Real.exp (-(c / 2) * innerT β s X ^ 5) := by
  have hlβ : 0 < Real.log β := Real.log_pos hβ
  set κ₂ : ℝ := Real.log (3 * (1 + |μ|)) with hκ₂
  have hκ₂0 : 0 ≤ κ₂ := Real.log_nonneg (by nlinarith [abs_nonneg μ])
  set A' : ℝ := Ar * Real.log β with hA'
  have hA'0 : 0 ≤ A' := by positivity
  set a₂ : ℝ := 8 + 4 * κ₂ + 8 * A' + 2 * (E * Real.log β) with ha₂
  have hev := rmom_ev_pow a₂ (c / 2) (by positivity) (show 7 < 9 by norm_num)
  filter_upwards [rgrid_param_facts hβ hs,
    (rgrid_tendsto_innerT hβ hs).eventually hev,
    (rgrid_tendsto_innerT hβ hs).eventually (eventually_ge_atTop 1)] with X hf hpoly ht1
  intro j hj
  obtain ⟨-, ht0, hL, -, -, hu, hu', hw, -, -, -, hH⟩ := hf
  set t := innerT β s X with ht
  set L := plawL β s X
  set H := innerH β s X
  set u := innerU β s X
  have het : 1 ≤ Real.exp t := Real.one_le_exp ht0
  have hH1 : 1 ≤ H := by rw [hH]; exact Real.one_le_exp (by positivity)
  have hHA : 1 ≤ H ^ Ar := one_le_pow₀ hH1
  have hL0 : 0 ≤ L := by rw [hL]; exact (Real.exp_pos t).le
  -- the base of the `j`-th power
  set x : ℝ := (L + 2) * (H ^ Ar + |μ| * L) with hx
  have hx1 : 1 ≤ x := by
    have : 1 ≤ L + 2 := by linarith
    have : 1 ≤ H ^ Ar + |μ| * L := by nlinarith [abs_nonneg μ]
    nlinarith
  have hlogx : Real.log x ≤ 2 * t + κ₂ + A' * (t ^ 5 + 1) := by
    have hle : x ≤ Real.exp (2 * t + κ₂ + A' * (t ^ 5 + 1)) := by
      have h1 : L + 2 ≤ 3 * Real.exp t := by rw [hL]; linarith
      have h2 : H ^ Ar + |μ| * L ≤ (1 + |μ|) * Real.exp t * H ^ Ar := by
        have hA1 : H ^ Ar ≤ Real.exp t * H ^ Ar :=
          le_mul_of_one_le_left (by positivity) het
        have hA2 : |μ| * Real.exp t ≤ |μ| * Real.exp t * H ^ Ar :=
          le_mul_of_one_le_right (by positivity) hHA
        rw [hL]; linarith
      have h3 : H ^ Ar ≤ Real.exp (A' * (t ^ 5 + 1)) := by
        rw [hH, ← Real.exp_nat_mul, hA']
        refine Real.exp_le_exp.2 ?_
        have : (Ar : ℝ) * ((u : ℝ) * Real.log β) = Ar * Real.log β * u := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left hu' (by positivity)
      have h4 : Real.exp (2 * t + κ₂ + A' * (t ^ 5 + 1)) =
          3 * (1 + |μ|) * Real.exp t * Real.exp t * Real.exp (A' * (t ^ 5 + 1)) := by
        rw [Real.exp_add, Real.exp_add, hκ₂, Real.exp_log (by positivity),
          show 2 * t = t + t by ring, Real.exp_add]
        ring
      rw [h4, hx]
      calc (L + 2) * (H ^ Ar + |μ| * L) ≤ (3 * Real.exp t) * ((1 + |μ|) * Real.exp t * H ^ Ar) :=
            mul_le_mul h1 h2 (by nlinarith [abs_nonneg μ]) (by positivity)
        _ ≤ (3 * Real.exp t) * ((1 + |μ|) * Real.exp t * Real.exp (A' * (t ^ 5 + 1))) := by
            gcongr
        _ = _ := by ring
    calc Real.log x ≤ Real.log (Real.exp (2 * t + κ₂ + A' * (t ^ 5 + 1))) :=
          Real.log_le_log (by linarith) hle
      _ = _ := Real.log_exp _
  have hpow : (L + 2) ^ j * (H ^ Ar + |μ| * L) ^ j ≤
      Real.exp ((2 * t ^ 2 + 2) * (2 * t + κ₂ + A' * (t ^ 5 + 1))) := by
    rw [← mul_pow]
    exact rmom_pow_le_exp hx1 hj hlogx
  have hHE : H ^ E ≤ Real.exp (E * Real.log β * (t ^ 5 + 1)) := by
    rw [hH, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have : (E : ℝ) * ((u : ℝ) * Real.log β) = E * Real.log β * u := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hu' (by positivity)
  have hw' : Real.exp (-c * innerW β s X) ≤ Real.exp (-c * t ^ 9) := by
    refine Real.exp_le_exp.2 ?_
    nlinarith
  -- the polynomial in the exponent
  have hp : (2 * t ^ 2 + 2) * (2 * t + κ₂ + A' * (t ^ 5 + 1)) + E * Real.log β * (t ^ 5 + 1) ≤
      a₂ * (t ^ 7 + 1) := by
    have h2 : 2 * t ^ 2 + 2 ≤ 4 * t ^ 2 := by
      have : 1 ≤ t ^ 2 := one_le_pow₀ ht1
      linarith
    have ht5 : 1 ≤ t ^ 5 := one_le_pow₀ ht1
    have h1t : t ≤ t ^ 5 := by
      calc t = t ^ 1 := (pow_one t).symm
        _ ≤ t ^ 5 := pow_le_pow_right₀ ht1 (by norm_num)
    have h3 : 2 * t + κ₂ + A' * (t ^ 5 + 1) ≤ (2 + κ₂ + 2 * A') * t ^ 5 := by
      have : κ₂ ≤ κ₂ * t ^ 5 := le_mul_of_one_le_right hκ₂0 ht5
      have : A' ≤ A' * t ^ 5 := le_mul_of_one_le_right hA'0 ht5
      linarith
    have h4 : (2 * t ^ 2 + 2) * (2 * t + κ₂ + A' * (t ^ 5 + 1)) ≤
        4 * t ^ 2 * ((2 + κ₂ + 2 * A') * t ^ 5) :=
      mul_le_mul h2 h3 (by positivity) (by positivity)
    have h5 : 4 * t ^ 2 * ((2 + κ₂ + 2 * A') * t ^ 5) = (8 + 4 * κ₂ + 8 * A') * t ^ 7 := by ring
    have ht7 : t ^ 5 ≤ t ^ 7 := pow_le_pow_right₀ ht1 (by norm_num)
    have h6 : E * Real.log β * (t ^ 5 + 1) ≤ 2 * (E * Real.log β) * t ^ 7 := by
      have hE : (0 : ℝ) ≤ E * Real.log β := by positivity
      have : E * Real.log β * t ^ 5 ≤ E * Real.log β * t ^ 7 :=
        mul_le_mul_of_nonneg_left ht7 hE
      have : E * Real.log β ≤ E * Real.log β * t ^ 7 :=
        le_mul_of_one_le_right hE (one_le_pow₀ ht1)
      linarith
    have h7 : (0 : ℝ) ≤ a₂ := by positivity
    calc (2 * t ^ 2 + 2) * (2 * t + κ₂ + A' * (t ^ 5 + 1)) + E * Real.log β * (t ^ 5 + 1)
        ≤ (8 + 4 * κ₂ + 8 * A') * t ^ 7 + 2 * (E * Real.log β) * t ^ 7 :=
          add_le_add (h4.trans h5.le) h6
      _ = a₂ * t ^ 7 := by rw [ha₂]; ring
      _ ≤ a₂ * (t ^ 7 + 1) := by rw [mul_add, mul_one]; linarith
  set p1 := (2 * t ^ 2 + 2) * (2 * t + κ₂ + A' * (t ^ 5 + 1)) with hp1
  set p2 := E * Real.log β * (t ^ 5 + 1) with hp2
  set p3 := -c * t ^ 9 with hp3
  have hfin : p1 + p2 + p3 ≤ -(c / 2) * t ^ 5 := by
    have h1 : a₂ * (t ^ 7 + 1) ≤ c / 2 * t ^ 9 := hpoly
    have h2 : t ^ 5 ≤ t ^ 9 := pow_le_pow_right₀ ht1 (by norm_num)
    have h3 : c / 2 * t ^ 5 ≤ c / 2 * t ^ 9 := mul_le_mul_of_nonneg_left h2 (by positivity)
    rw [hp3]
    linarith
  have hHE0 : 0 ≤ H ^ E := by positivity
  calc (L + 2) ^ j * (H ^ Ar + |μ| * L) ^ j * (H ^ E * (K * Real.exp (-c * innerW β s X)))
      ≤ Real.exp p1 * (Real.exp p2 * (K * Real.exp p3)) := by
        refine mul_le_mul hpow (mul_le_mul hHE
          (mul_le_mul_of_nonneg_left hw' hK) (by positivity) (by positivity)) (by positivity)
          (by positivity)
    _ = K * Real.exp (p1 + p2 + p3) := by
        rw [Real.exp_add (p1 + p2) p3, Real.exp_add p1 p2]; ring
    _ ≤ K * Real.exp (-(c / 2) * t ^ 5) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hfin) hK

/-- The digit terms: `(L + 2)^j(β + |μ|L + 1)^j(2 + 2j)CH^{−c} ≤ 2Ce^{−(c log β/2)t⁵}`. -/
theorem rmom_ev_digit (hβ : 1 < β) (hs : 1 ≤ s) (μ : ℝ) {C c : ℝ} (hC : 0 ≤ C)
    (hc : 0 < c) :
    ∀ᶠ X : ℝ in atTop, ∀ j : ℕ, (j : ℝ) ≤ 2 * innerT β s X ^ 2 + 2 →
      (plawL β s X + 2) ^ j * (β + |μ| * plawL β s X + 1) ^ j *
          (2 * (C * innerH β s X ^ (-c)) + j * (C * innerH β s X ^ (-c)) +
            j * (C * innerH β s X ^ (-c))) ≤
        2 * C * Real.exp (-(c * Real.log β / 2) * innerT β s X ^ 5) := by
  have hlβ : 0 < Real.log β := Real.log_pos hβ
  set κ₁ : ℝ := Real.log (3 * (β + |μ| + 1)) with hκ₁
  have hκ₁0 : 0 ≤ κ₁ := Real.log_nonneg (by nlinarith [abs_nonneg μ])
  set a₁ : ℝ := 8 + 4 * (κ₁ + 1) with ha₁
  have hev := rmom_ev_pow a₁ (c * Real.log β / 2) (by positivity) (show 3 < 5 by norm_num)
  filter_upwards [rgrid_param_facts hβ hs, rmom_H_rpow_neg_le hβ hs hc.le,
    (rgrid_tendsto_innerT hβ hs).eventually hev,
    (rgrid_tendsto_innerT hβ hs).eventually (eventually_ge_atTop 1)] with X hf hHc hpoly ht1
  intro j hj
  obtain ⟨-, ht0, hL, -, -, hu, hu', -, -, -, -, hH⟩ := hf
  set t := innerT β s X with ht
  set L := plawL β s X
  set H := innerH β s X
  have hL0 : 0 ≤ L := by rw [hL]; exact (Real.exp_pos t).le
  set x : ℝ := (L + 2) * (β + |μ| * L + 1) with hx
  have hx1 : 1 ≤ x := by
    have : 1 ≤ L + 2 := by linarith
    have : 1 ≤ β + |μ| * L + 1 := by nlinarith [abs_nonneg μ]
    nlinarith
  have hlogx : Real.log x ≤ 2 * t + κ₁ := by
    have hle : x ≤ Real.exp (2 * t + κ₁) := by
      have het : 1 ≤ Real.exp t := Real.one_le_exp ht0
      have h1 : L + 2 ≤ 3 * Real.exp t := by rw [hL]; linarith
      have h2 : β + |μ| * L + 1 ≤ (β + |μ| + 1) * Real.exp t := by
        rw [hL]; nlinarith [abs_nonneg μ, Real.exp_pos t]
      have h4 : Real.exp (2 * t + κ₁) = 3 * (β + |μ| + 1) * Real.exp t * Real.exp t := by
        rw [Real.exp_add, hκ₁, Real.exp_log (by positivity), show 2 * t = t + t by ring,
          Real.exp_add]
        ring
      rw [h4, hx]
      calc (L + 2) * (β + |μ| * L + 1) ≤ (3 * Real.exp t) * ((β + |μ| + 1) * Real.exp t) :=
            mul_le_mul h1 h2 (by nlinarith [abs_nonneg μ]) (by positivity)
        _ = _ := by ring
    calc Real.log x ≤ Real.log (Real.exp (2 * t + κ₁)) := Real.log_le_log (by linarith) hle
      _ = _ := Real.log_exp _
  have hpow : (L + 2) ^ j * (β + |μ| * L + 1) ^ j ≤ Real.exp ((2 * t ^ 2 + 2) * (2 * t + κ₁)) := by
    rw [← mul_pow]
    exact rmom_pow_le_exp hx1 hj hlogx
  have hj2 : 2 + 2 * (j : ℝ) ≤ 2 * Real.exp (2 * t ^ 2 + 2) := by
    have := Real.add_one_le_exp (2 * t ^ 2 + 2)
    linarith
  have hfac : 2 * (C * H ^ (-c)) + j * (C * H ^ (-c)) + j * (C * H ^ (-c)) =
      (2 + 2 * (j : ℝ)) * C * H ^ (-c) := by ring
  rw [hfac]
  have hp : (2 * t ^ 2 + 2) * (2 * t + κ₁) + (2 * t ^ 2 + 2) ≤ a₁ * (t ^ 3 + 1) := by
    have h3 : t ^ 2 ≤ t ^ 3 := pow_le_pow_right₀ ht1 (by norm_num)
    have h1 : t ≤ t ^ 3 := by
      calc t = t ^ 1 := (pow_one t).symm
        _ ≤ t ^ 3 := pow_le_pow_right₀ ht1 (by norm_num)
    have e : (2 * t ^ 2 + 2) * (2 * t + κ₁) + (2 * t ^ 2 + 2) =
        4 * (t ^ 2 * t) + 2 * (κ₁ + 1) * t ^ 2 + 4 * t + 2 * (κ₁ + 1) := by ring
    have e2 : t ^ 2 * t = t ^ 3 := by ring
    rw [e, e2, ha₁]
    nlinarith
  set p1 := (2 * t ^ 2 + 2) * (2 * t + κ₁) with hp1
  set p2 := 2 * t ^ 2 + 2 with hp2
  set p3 := -(c * Real.log β) * t ^ 5 with hp3
  have hfin : p1 + p2 + p3 ≤ -(c * Real.log β / 2) * t ^ 5 := by
    have h1 : a₁ * (t ^ 3 + 1) ≤ c * Real.log β / 2 * t ^ 5 := hpoly
    rw [hp3]
    linarith
  have hH0 : 0 ≤ H := by rw [hH]; positivity
  have hHc0 : 0 ≤ H ^ (-c) := Real.rpow_nonneg hH0 _
  have hj0 : (0 : ℝ) ≤ 2 + 2 * (j : ℝ) := by positivity
  calc (L + 2) ^ j * (β + |μ| * L + 1) ^ j * ((2 + 2 * (j : ℝ)) * C * H ^ (-c))
      ≤ Real.exp p1 * ((2 * Real.exp p2) * C * Real.exp p3) := by
        refine mul_le_mul hpow (mul_le_mul (mul_le_mul_of_nonneg_right hj2 hC) hHc hHc0
          (by positivity)) (by positivity) (by positivity)
    _ = 2 * C * Real.exp (p1 + p2 + p3) := by
        rw [Real.exp_add (p1 + p2) p3, Real.exp_add p1 p2]; ring
    _ ≤ 2 * C * Real.exp (-(c * Real.log β / 2) * t ^ 5) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hfin) (by positivity)

/-- Paper, (cllt:pmom): the absorption of all error terms into `C_m e^{−c_m t⁵}`. -/
theorem rmom_ev_final (hβ : 1 < β) (hs : 1 ≤ s) (μ : ℝ) {C c C₂ c₂ Ci : ℝ} (hC : 0 ≤ C)
    (hc : 0 < c) (hC₂ : 0 ≤ C₂) (hc₂ : 0 < c₂) (hCi : 0 ≤ Ci) (Ar E₁ E₂ : ℕ) :
    ∃ cm Cm : ℝ, 0 < cm ∧ ∀ᶠ X : ℝ in atTop, ∀ j : ℕ, (j : ℝ) ≤ 2 * innerT β s X ^ 2 + 2 →
      (plawL β s X + 2) ^ j *
          ((β + |μ| * plawL β s X + 1) ^ j *
              (2 * (C * innerH β s X ^ (-c)) + j * (C * innerH β s X ^ (-c)) +
                j * (C * innerH β s X ^ (-c))) +
            (innerH β s X ^ Ar + |μ| * plawL β s X) ^ j *
              (innerH β s X ^ E₁ * (C₂ * Real.exp (-c₂ * innerW β s X)) +
                Ci * innerH β s X ^ E₂ * (β ^ innerW β s X)⁻¹ / Real.pi)) ≤
        Cm * Real.exp (-cm * innerT β s X ^ 5) := by
  have hlβ : 0 < Real.log β := Real.log_pos hβ
  set cm : ℝ := min (min (c * Real.log β / 2) (c₂ / 2)) (Real.log β / 2) with hcm
  have hcm0 : 0 < cm := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  refine ⟨cm, 2 * C + C₂ + Ci / Real.pi, hcm0, ?_⟩
  filter_upwards [rmom_ev_digit hβ hs μ hC hc, rmom_ev_mass hβ hs μ Ar E₁ hC₂ hc₂,
    rmom_ev_mass hβ hs μ Ar E₂ (K := Ci / Real.pi) (by positivity) hlβ,
    (rgrid_tendsto_innerT hβ hs).eventually (eventually_ge_atTop 0)] with X h1 h2 h3 ht0
  intro j hj
  have hβw : (β ^ innerW β s X)⁻¹ = Real.exp (-Real.log β * innerW β s X) := by
    rw [← Real.exp_log (pow_pos (by linarith : (0 : ℝ) < β) _), ← Real.exp_neg, Real.log_pow]
    ring_nf
  have h3' := h3 j hj
  have e3 : Ci * innerH β s X ^ E₂ * (β ^ innerW β s X)⁻¹ / Real.pi =
      innerH β s X ^ E₂ * (Ci / Real.pi * Real.exp (-Real.log β * innerW β s X)) := by
    rw [hβw]; ring
  rw [e3]
  have ht5 : 0 ≤ innerT β s X ^ 5 := by positivity
  have hm1 : Real.exp (-(c * Real.log β / 2) * innerT β s X ^ 5) ≤
      Real.exp (-cm * innerT β s X ^ 5) := by
    refine Real.exp_le_exp.2 ?_
    have : cm ≤ c * Real.log β / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    nlinarith
  have hm2 : Real.exp (-(c₂ / 2) * innerT β s X ^ 5) ≤ Real.exp (-cm * innerT β s X ^ 5) := by
    refine Real.exp_le_exp.2 ?_
    have : cm ≤ c₂ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    nlinarith
  have hm3 : Real.exp (-(Real.log β / 2) * innerT β s X ^ 5) ≤
      Real.exp (-cm * innerT β s X ^ 5) := by
    refine Real.exp_le_exp.2 ?_
    have : cm ≤ Real.log β / 2 := min_le_right _ _
    nlinarith
  have hA := h1 j hj
  have hB := h2 j hj
  have hpi : 0 ≤ Ci / Real.pi := by positivity
  have e : (plawL β s X + 2) ^ j *
          ((β + |μ| * plawL β s X + 1) ^ j *
              (2 * (C * innerH β s X ^ (-c)) + j * (C * innerH β s X ^ (-c)) +
                j * (C * innerH β s X ^ (-c))) +
            (innerH β s X ^ Ar + |μ| * plawL β s X) ^ j *
              (innerH β s X ^ E₁ * (C₂ * Real.exp (-c₂ * innerW β s X)) +
                innerH β s X ^ E₂ * (Ci / Real.pi * Real.exp (-Real.log β * innerW β s X)))) =
      (plawL β s X + 2) ^ j * (β + |μ| * plawL β s X + 1) ^ j *
          (2 * (C * innerH β s X ^ (-c)) + j * (C * innerH β s X ^ (-c)) +
            j * (C * innerH β s X ^ (-c))) +
        (plawL β s X + 2) ^ j * (innerH β s X ^ Ar + |μ| * plawL β s X) ^ j *
          (innerH β s X ^ E₁ * (C₂ * Real.exp (-c₂ * innerW β s X))) +
        (plawL β s X + 2) ^ j * (innerH β s X ^ Ar + |μ| * plawL β s X) ^ j *
          (innerH β s X ^ E₂ * (Ci / Real.pi * Real.exp (-Real.log β * innerW β s X))) := by
    ring
  rw [e]
  have hC2 : 0 ≤ 2 * C := by positivity
  calc _ ≤ 2 * C * Real.exp (-(c * Real.log β / 2) * innerT β s X ^ 5) +
        C₂ * Real.exp (-(c₂ / 2) * innerT β s X ^ 5) +
        Ci / Real.pi * Real.exp (-(Real.log β / 2) * innerT β s X ^ 5) := by
          linarith
    _ ≤ 2 * C * Real.exp (-cm * innerT β s X ^ 5) + C₂ * Real.exp (-cm * innerT β s X ^ 5) +
        Ci / Real.pi * Real.exp (-cm * innerT β s X ^ 5) := by gcongr
    _ = (2 * C + C₂ + Ci / Real.pi) * Real.exp (-cm * innerT β s X ^ 5) := by ring

end GelfondSarnak.LocalLaws
