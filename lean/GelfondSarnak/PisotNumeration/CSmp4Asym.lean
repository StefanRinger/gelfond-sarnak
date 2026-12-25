import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Elementary power estimates for the box errors

Real inequalities used in the Type I and Type II assemblies of the paper,
Proposition `c:arithmetic-sampling`:

* `csmp4_weyl_ok`: the two coefficient conditions of `csmp4_cell_count` from power bounds;
* `csmp4_T2`: the grid-bad error `2 n_S #labels 64^d V_b (L + R^d L^{1−κ}) / Y`;
* `csmp4_T3`: the terminal-change error `N^{K_0} n_S (w+1)((G/β^h + 1)/δ + 1) / Y`;
* `csmp4_short`: the error `#J / Y` of a short interval.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

theorem csmp4_rpow_le_rpow_neg {Y a b : ℝ} (hY : 1 ≤ Y) (h : b ≤ a) : Y ^ (-a) ≤ Y ^ (-b) :=
  Real.rpow_le_rpow_of_exponent_le hY (by linarith)

/-- The coefficient conditions of the cell count. -/
theorem csmp4_weyl_ok {Λ Lc A R Cξ cξ η s U₀ D₀ : ℝ} {d : ℕ} (hΛ : 1 ≤ Λ) (hLc : Λ ≤ Lc)
    (hLc8 : Lc ≤ 8 * Λ) (hη0 : 0 < η) (hη1 : η ≤ 1) (hs : η ≤ s) (hR : 0 ≤ R) (hA0 : 0 ≤ A)
    (hCξ : 0 < Cξ) (hcξ : 0 < cξ) (hup : A * R ≤ U₀ * Λ ^ (-(2 * η)))
    (hlow : D₀ * Λ ^ (2 * η - s) * R ^ (d - 1) ≤ A) (hbig1 : 8 * U₀ * Cξ ≤ Λ ^ η)
    (hbig2 : 1 ≤ D₀ * cξ * Λ ^ η) :
    A * Cξ * R ≤ Lc ^ (-η) ∧ Lc ^ (η - s) * R ^ (d - 1) ≤ A * cξ := by
  have hΛ0 : 0 < Λ := by linarith
  have hLc0 : 0 < Lc := by linarith
  have hΛη : 0 < Λ ^ η := Real.rpow_pos_of_pos hΛ0 _
  constructor
  · have h1 : A * Cξ * R ≤ U₀ * Cξ * Λ ^ (-(2 * η)) := by nlinarith
    have h2 : (8 * Λ) ^ (-η) ≤ Lc ^ (-η) :=
      Real.rpow_le_rpow_of_nonpos hLc0 hLc8 (by linarith)
    have h3 : (8 * Λ) ^ (-η) = 8 ^ (-η) * Λ ^ (-η) := Real.mul_rpow (by norm_num) hΛ0.le
    have h4 : (8 : ℝ) ^ (-η) ≥ 1 / 8 := by
      rw [Real.rpow_neg (by norm_num), ge_iff_le, one_div]
      apply inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
      calc (8 : ℝ) ^ η ≤ 8 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hη1
        _ = 8 := Real.rpow_one 8
    have h5 : Λ ^ (-(2 * η)) = Λ ^ (-η) * (Λ ^ η)⁻¹ := by
      rw [← Real.rpow_neg hΛ0.le, ← Real.rpow_add hΛ0]; congr 1; ring
    have hΛm : 0 < Λ ^ (-η) := Real.rpow_pos_of_pos hΛ0 _
    have h6 : U₀ * Cξ * Λ ^ (-(2 * η)) ≤ 1 / 8 * Λ ^ (-η) := by
      rw [h5]
      have : U₀ * Cξ * (Λ ^ η)⁻¹ ≤ 1 / 8 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hΛη]; linarith
      calc U₀ * Cξ * (Λ ^ (-η) * (Λ ^ η)⁻¹) = Λ ^ (-η) * (U₀ * Cξ * (Λ ^ η)⁻¹) := by ring
        _ ≤ Λ ^ (-η) * (1 / 8) := mul_le_mul_of_nonneg_left this hΛm.le
        _ = 1 / 8 * Λ ^ (-η) := by ring
    calc A * Cξ * R ≤ U₀ * Cξ * Λ ^ (-(2 * η)) := h1
      _ ≤ 1 / 8 * Λ ^ (-η) := h6
      _ ≤ 8 ^ (-η) * Λ ^ (-η) := mul_le_mul_of_nonneg_right h4 hΛm.le
      _ = (8 * Λ) ^ (-η) := h3.symm
      _ ≤ Lc ^ (-η) := h2
  · have hRd : 0 ≤ R ^ (d - 1) := pow_nonneg hR _
    have h1 : Lc ^ (η - s) ≤ Λ ^ (η - s) :=
      Real.rpow_le_rpow_of_nonpos hΛ0 hLc (by linarith)
    have h2 : Λ ^ (η - s) ≤ D₀ * cξ * Λ ^ (2 * η - s) := by
      have : Λ ^ (2 * η - s) = Λ ^ (η - s) * Λ ^ η := by
        rw [← Real.rpow_add hΛ0]; congr 1; ring
      rw [this]
      have hp : 0 < Λ ^ (η - s) := Real.rpow_pos_of_pos hΛ0 _
      nlinarith
    calc Lc ^ (η - s) * R ^ (d - 1) ≤ D₀ * cξ * Λ ^ (2 * η - s) * R ^ (d - 1) :=
          mul_le_mul_of_nonneg_right (h1.trans h2) hRd
      _ = cξ * (D₀ * Λ ^ (2 * η - s) * R ^ (d - 1)) := by ring
      _ ≤ cξ * A := mul_le_mul_of_nonneg_left hlow hcξ.le
      _ = A * cξ := by ring

/-- The grid-bad error. -/
theorem csmp4_T2 {d : ℕ} {Y Q R Lc cnt Ccnt Cw cw κ ε ζ nS bβ : ℝ} (hY : 1 ≤ Y) (hQ1 : 1 ≤ Q)
    (hcw : 0 < cw) (hbβ : 0 ≤ bβ) (hQc : Q ^ (-cw) ≤ bβ * Y ^ (-(ζ * ε * cw))) (hR0 : 0 ≤ R)
    (hRd : R ^ d ≤ 2 ^ d * Y ^ (10 * ε * d * ζ)) (hLc1 : 1 ≤ Lc) (hLc : Lc ≤ 2 * Y)
    (hκ : 0 < κ) (hεκ : 10 * ε * d * ζ ≤ min κ 1 / 2) (hcnt0 : 0 ≤ cnt) (hcnt : cnt ≤ Ccnt)
    (hnS : 0 ≤ nS) (hCw : 0 ≤ Cw) :
    2 * (1 * nS * cnt * (64 ^ d * (Cw * Q ^ (-cw)) * (Lc + R ^ d * Lc ^ (1 - κ)))) / Y ≤
      2 * nS * Ccnt * 64 ^ d * Cw * (2 * bβ + 2 ^ (d + 1)) *
        (Y ^ (-(ζ * ε * cw)) + Y ^ (-(min κ 1 / 2))) := by
  set κ' := min κ 1 with hκ'
  have hY0 : 0 < Y := by linarith
  have hκ'1 : κ' ≤ 1 := min_le_right _ _
  have hκ'κ : κ' ≤ κ := min_le_left _ _
  have hκ'0 : 0 < κ' := lt_min hκ one_pos
  have hL1 : Lc ^ (1 - κ) ≤ 2 * Y ^ (1 - κ') := by
    calc Lc ^ (1 - κ) ≤ Lc ^ (1 - κ') := Real.rpow_le_rpow_of_exponent_le hLc1 (by linarith)
      _ ≤ (2 * Y) ^ (1 - κ') := Real.rpow_le_rpow (by linarith) hLc (by linarith)
      _ = 2 ^ (1 - κ') * Y ^ (1 - κ') := Real.mul_rpow (by norm_num) hY0.le
      _ ≤ 2 * Y ^ (1 - κ') := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hY0.le _)
          calc (2 : ℝ) ^ (1 - κ') ≤ 2 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 2 := Real.rpow_one 2
  have hL2 : R ^ d * Lc ^ (1 - κ) ≤ 2 ^ (d + 1) * Y * Y ^ (-(κ' / 2)) := by
    have hp : 0 ≤ Lc ^ (1 - κ) := Real.rpow_nonneg (by linarith) _
    calc R ^ d * Lc ^ (1 - κ) ≤ (2 ^ d * Y ^ (10 * ε * d * ζ)) * (2 * Y ^ (1 - κ')) :=
          mul_le_mul hRd hL1 hp (by positivity)
      _ = 2 ^ (d + 1) * Y ^ (10 * ε * d * ζ + (1 - κ')) := by
          rw [Real.rpow_add hY0, pow_succ]; ring
      _ ≤ 2 ^ (d + 1) * Y ^ (1 + -(κ' / 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le hY (by linarith)
      _ = 2 ^ (d + 1) * Y * Y ^ (-(κ' / 2)) := by
          rw [Real.rpow_add hY0, Real.rpow_one]; ring
  have hsum : (Lc + R ^ d * Lc ^ (1 - κ)) / Y ≤ 2 + 2 ^ (d + 1) * Y ^ (-(κ' / 2)) := by
    rw [div_le_iff₀ hY0]
    nlinarith
  have hQ0 : 0 ≤ Q ^ (-cw) := Real.rpow_nonneg (by linarith) _
  have hQle1 : Q ^ (-cw) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hQ1 (by linarith)
  have hYa : 0 ≤ Y ^ (-(ζ * ε * cw)) := Real.rpow_nonneg hY0.le _
  have hYb : 0 ≤ Y ^ (-(κ' / 2)) := Real.rpow_nonneg hY0.le _
  have hYb1 : Y ^ (-(κ' / 2)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hY (by linarith)
  have hYa1 : Y ^ (-(ζ * ε * cw)) ≤ 1 ∨ True := Or.inr trivial
  clear hYa1
  have hcore : Q ^ (-cw) * ((Lc + R ^ d * Lc ^ (1 - κ)) / Y) ≤
      (2 * bβ + 2 ^ (d + 1)) * (Y ^ (-(ζ * ε * cw)) + Y ^ (-(κ' / 2))) := by
    have hpd : (0 : ℝ) ≤ 2 ^ (d + 1) := by positivity
    calc Q ^ (-cw) * ((Lc + R ^ d * Lc ^ (1 - κ)) / Y)
        ≤ Q ^ (-cw) * (2 + 2 ^ (d + 1) * Y ^ (-(κ' / 2))) := mul_le_mul_of_nonneg_left hsum hQ0
      _ = 2 * Q ^ (-cw) + Q ^ (-cw) * (2 ^ (d + 1) * Y ^ (-(κ' / 2))) := by ring
      _ ≤ 2 * (bβ * Y ^ (-(ζ * ε * cw))) + 1 * (2 ^ (d + 1) * Y ^ (-(κ' / 2))) := by
          gcongr
      _ ≤ (2 * bβ + 2 ^ (d + 1)) * (Y ^ (-(ζ * ε * cw)) + Y ^ (-(κ' / 2))) := by
          nlinarith [mul_nonneg hbβ hYb, mul_nonneg hpd hYa]
  have hK : 0 ≤ 2 * nS * 64 ^ d * Cw := by positivity
  calc 2 * (1 * nS * cnt * (64 ^ d * (Cw * Q ^ (-cw)) * (Lc + R ^ d * Lc ^ (1 - κ)))) / Y
      = (2 * nS * 64 ^ d * Cw) * cnt * (Q ^ (-cw) * ((Lc + R ^ d * Lc ^ (1 - κ)) / Y)) := by
        ring
    _ ≤ (2 * nS * 64 ^ d * Cw) * Ccnt * ((2 * bβ + 2 ^ (d + 1)) *
          (Y ^ (-(ζ * ε * cw)) + Y ^ (-(κ' / 2)))) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hcnt hK) hcore
          (mul_nonneg hQ0 (by positivity)) (mul_nonneg hK (hcnt0.trans hcnt))
    _ = _ := by ring

/-- The terminal-change error. -/
theorem csmp4_T3 {Y N wm Gh δsp nS CG K0 ζ τ δ ε : ℝ} (hY : 1 ≤ Y) (hN : N = Y ^ ζ)
    (hζ : 0 ≤ ζ) (hwm0 : 0 ≤ wm) (hwm : wm + 1 ≤ 3 * N ^ (3 : ℝ) * Y ^ (2 * τ))
    (hGh0 : 0 ≤ Gh) (hGh : Gh ≤ CG * Y ^ (2 * δ) * N ^ (2 * ε)) (hδsp : 0 < δsp)
    (hnS : 0 ≤ nS) (hCG : 0 ≤ CG) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hK0 : 0 ≤ K0)
    (hexp : ζ * (K0 + 3 + 2 * ε) + 2 * τ + 2 * δ ≤ 1 / 2) :
    N ^ K0 * (1 * nS * ((wm + 1) * ((Gh + 1) / δsp + 1))) / Y ≤
      3 * nS * ((CG + 1 + δsp) / δsp) * Y ^ (-(1 / 2 : ℝ)) := by
  have hY0 : 0 < Y := by linarith
  have hN1 : 1 ≤ N := by rw [hN]; exact Real.one_le_rpow hY hζ
  have hN0 : 0 < N := by linarith
  have hY2 : 1 ≤ Y ^ (2 * δ) := Real.one_le_rpow hY (by linarith)
  have hN2 : 1 ≤ N ^ (2 * ε) := Real.one_le_rpow hN1 (by linarith)
  have hP1 : 1 ≤ Y ^ (2 * δ) * N ^ (2 * ε) := one_le_mul_of_one_le_of_one_le hY2 hN2
  have hfac : (Gh + 1) / δsp + 1 ≤ (CG + 1 + δsp) / δsp * (Y ^ (2 * δ) * N ^ (2 * ε)) := by
    rw [div_add_one hδsp.ne', div_mul_eq_mul_div, div_le_div_iff_of_pos_right hδsp]
    nlinarith
  have hfac0 : 0 ≤ (Gh + 1) / δsp + 1 := by positivity
  have hNK : 0 ≤ N ^ K0 := Real.rpow_nonneg hN0.le _
  have hmain : N ^ K0 * ((wm + 1) * ((Gh + 1) / δsp + 1)) ≤
      3 * ((CG + 1 + δsp) / δsp) * (N ^ (K0 + 3 + 2 * ε) * Y ^ (2 * τ + 2 * δ)) := by
    have e1 : N ^ (K0 + 3 + 2 * ε) = N ^ K0 * N ^ (3 : ℝ) * N ^ (2 * ε) := by
      rw [Real.rpow_add hN0, Real.rpow_add hN0]
    have e2 : Y ^ (2 * τ + 2 * δ) = Y ^ (2 * τ) * Y ^ (2 * δ) := Real.rpow_add hY0 _ _
    rw [e1, e2]
    have hw1 : 0 ≤ wm + 1 := by linarith
    calc N ^ K0 * ((wm + 1) * ((Gh + 1) / δsp + 1))
        ≤ N ^ K0 * ((3 * N ^ (3 : ℝ) * Y ^ (2 * τ)) *
          ((CG + 1 + δsp) / δsp * (Y ^ (2 * δ) * N ^ (2 * ε)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hwm hfac hfac0 (by positivity)) hNK
      _ = _ := by ring
  have hexpY : N ^ (K0 + 3 + 2 * ε) * Y ^ (2 * τ + 2 * δ) ≤ Y * Y ^ (-(1 / 2 : ℝ)) := by
    rw [hN, ← Real.rpow_mul hY0.le, ← Real.rpow_add hY0]
    calc Y ^ (ζ * (K0 + 3 + 2 * ε) + (2 * τ + 2 * δ)) ≤ Y ^ (1 + -(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hY (by linarith)
      _ = Y * Y ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_add hY0, Real.rpow_one]
  have hC : 0 ≤ 3 * ((CG + 1 + δsp) / δsp) := by positivity
  rw [div_le_iff₀ hY0]
  calc N ^ K0 * (1 * nS * ((wm + 1) * ((Gh + 1) / δsp + 1)))
      = nS * (N ^ K0 * ((wm + 1) * ((Gh + 1) / δsp + 1))) := by ring
    _ ≤ nS * (3 * ((CG + 1 + δsp) / δsp) * (N ^ (K0 + 3 + 2 * ε) * Y ^ (2 * τ + 2 * δ))) :=
        mul_le_mul_of_nonneg_left hmain hnS
    _ ≤ nS * (3 * ((CG + 1 + δsp) / δsp) * (Y * Y ^ (-(1 / 2 : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexpY hC) hnS
    _ = _ := by ring

/-- The error of a short interval. -/
theorem csmp4_short {Y N cardJ e ζ : ℝ} (hY : 1 ≤ Y) (hN : N = Y ^ ζ) (hζ : 0 ≤ ζ)
    (he : 0 ≤ e) (hJ : cardJ ≤ N ^ e + 1) (hexp : ζ * e ≤ 1 / 2) :
    cardJ / Y ≤ 2 * Y ^ (-(1 / 2 : ℝ)) := by
  have hY0 : 0 < Y := by linarith
  have h1 : N ^ e = Y ^ (ζ * e) := by rw [hN, ← Real.rpow_mul hY0.le]
  have h2 : Y ^ (ζ * e) ≤ Y ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY hexp
  have h3 : 1 ≤ Y ^ (1 / 2 : ℝ) := Real.one_le_rpow hY (by norm_num)
  have h4 : cardJ ≤ 2 * Y ^ (1 / 2 : ℝ) := by rw [h1] at hJ; linarith
  have h5 : Y ^ (-(1 / 2 : ℝ)) = Y ^ (1 / 2 : ℝ) / Y := by
    rw [show -(1 / 2 : ℝ) = 1 / 2 - 1 by norm_num, Real.rpow_sub hY0, Real.rpow_one]
  rw [h5, mul_div_assoc']
  exact div_le_div_of_nonneg_right h4 hY0.le

end GelfondSarnak.PisotNumeration

namespace GelfondSarnak.PisotNumeration

/-- Type I: the power bounds for the coefficient conditions of the cell count
(`A = lc_0 m^s / β^B`, `N Q² ≤ β^B ≤ X^{s−δ}`, `X = m Y`, `N = Y^ζ`). -/
theorem csmp4_weylI {Y X N Q R m βB lc0 ζ ε δ : ℝ} {s d : ℕ}
    (hY : 1 ≤ Y) (hN : N = Y ^ ζ) (hζ : 0 < ζ) (hX : X = m * Y) (hm : 1 ≤ m)
    (hms : m ^ s ≤ N ^ (1 / 1000 : ℝ)) (hQ1 : 1 ≤ Q) (hQ : Q ≤ N ^ ε) (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 100) (hδ : 0 < δ) (hδs : δ ≤ s) (hexp : ζ / 2 + 10 * ε * d * ζ ≤ δ)
    (hR0 : 0 ≤ R) (hR : R ≤ 2 * Q ^ 10) (hβB1 : N * Q ^ 2 ≤ βB)
    (hβB2 : βB ≤ X ^ ((s : ℝ) - δ)) (hlc0 : 0 < lc0) :
    lc0 * m ^ s / βB * R ≤ 2 * lc0 * Y ^ (-(2 * (ζ / 4))) ∧
      lc0 / 2 ^ d * Y ^ (2 * (ζ / 4) - s) * R ^ (d - 1) ≤ lc0 * m ^ s / βB := by
  have hY0 : 0 < Y := by linarith
  have hN1 : 1 ≤ N := by rw [hN]; exact Real.one_le_rpow hY hζ.le
  have hN0 : 0 < N := by linarith
  have hQ0 : 0 < Q := by linarith
  have hβB0 : 0 < βB := lt_of_lt_of_le (by positivity) hβB1
  have hm0 : 0 < m := by linarith
  constructor
  · -- upper bound
    have hQ8 : Q ^ 8 ≤ N ^ (8 * ε) := by
      rw [show (8 : ℝ) * ε = ε * (8 : ℕ) by push_cast; ring, Real.rpow_mul_natCast hN0.le]
      exact pow_le_pow_left₀ hQ0.le hQ 8
    have h1 : lc0 * m ^ s / βB * R ≤ lc0 * N ^ (1 / 1000 : ℝ) / (N * Q ^ 2) * (2 * Q ^ 10) := by
      apply mul_le_mul _ hR hR0 (by positivity)
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hms hlc0.le) (by positivity)
        hβB1
    have h2 : lc0 * N ^ (1 / 1000 : ℝ) / (N * Q ^ 2) * (2 * Q ^ 10) =
        2 * lc0 * (N ^ (1 / 1000 : ℝ) * Q ^ 8 / N) := by
      field_simp
    have h3 : N ^ (1 / 1000 : ℝ) * Q ^ 8 / N ≤ N ^ (-(1 / 2 : ℝ)) := by
      rw [div_le_iff₀ hN0]
      calc N ^ (1 / 1000 : ℝ) * Q ^ 8 ≤ N ^ (1 / 1000 : ℝ) * N ^ (8 * ε) :=
            mul_le_mul_of_nonneg_left hQ8 (by positivity)
        _ = N ^ (1 / 1000 + 8 * ε) := (Real.rpow_add hN0 _ _).symm
        _ ≤ N ^ (-(1 / 2 : ℝ) + 1) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
        _ = N ^ (-(1 / 2 : ℝ)) * N := by rw [Real.rpow_add hN0, Real.rpow_one]
    have h4 : N ^ (-(1 / 2 : ℝ)) = Y ^ (-(2 * (ζ / 4))) := by
      rw [hN, ← Real.rpow_mul hY0.le]; congr 1; ring
    calc lc0 * m ^ s / βB * R ≤ _ := h1
      _ = _ := h2
      _ ≤ 2 * lc0 * N ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by rw [h4]
  · -- lower bound
    have hXs : X ^ ((s : ℝ) - δ) = m ^ ((s : ℝ) - δ) * Y ^ ((s : ℝ) - δ) := by
      rw [hX, Real.mul_rpow hm0.le hY0.le]
    have hmδ : m ^ ((s : ℝ) - δ) ≤ m ^ s := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hm (by linarith)
    have hA : lc0 * Y ^ (δ - s) ≤ lc0 * m ^ s / βB := by
      rw [le_div_iff₀ hβB0]
      have hYp : 0 < Y ^ (δ - s) := Real.rpow_pos_of_pos hY0 _
      calc lc0 * Y ^ (δ - s) * βB ≤ lc0 * Y ^ (δ - s) * (m ^ s * Y ^ ((s : ℝ) - δ)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [hXs] at hβB2
            exact hβB2.trans (mul_le_mul_of_nonneg_right hmδ (by positivity))
        _ = lc0 * m ^ s * (Y ^ (δ - s) * Y ^ ((s : ℝ) - δ)) := by ring
        _ = lc0 * m ^ s := by
            rw [← Real.rpow_add hY0, show δ - (s : ℝ) + ((s : ℝ) - δ) = 0 by ring,
              Real.rpow_zero, mul_one]
    have hRd : R ^ (d - 1) ≤ 2 ^ d * N ^ (10 * ε * d) := by
      have h1 : R ^ (d - 1) ≤ (2 * Q ^ 10) ^ (d - 1) := pow_le_pow_left₀ hR0 hR _
      have h2 : (2 * Q ^ 10) ^ (d - 1) ≤ (2 * Q ^ 10) ^ d :=
        pow_le_pow_right₀ (by nlinarith [one_le_pow₀ (n := 10) hQ1]) (Nat.sub_le d 1)
      have h3 : (2 * Q ^ 10) ^ d = 2 ^ d * (Q ^ (10 * d)) := by rw [mul_pow, ← pow_mul]
      have h4 : Q ^ (10 * d) ≤ N ^ (10 * ε * d) := by
        rw [show (10 : ℝ) * ε * d = ε * ((10 * d : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_mul_natCast hN0.le]
        exact pow_le_pow_left₀ hQ0.le hQ _
      calc R ^ (d - 1) ≤ (2 * Q ^ 10) ^ d := h1.trans h2
        _ = 2 ^ d * Q ^ (10 * d) := h3
        _ ≤ 2 ^ d * N ^ (10 * ε * d) := mul_le_mul_of_nonneg_left h4 (by positivity)
    have hNY : N ^ (10 * ε * d) = Y ^ (10 * ε * d * ζ) := by
      rw [hN, ← Real.rpow_mul hY0.le]; congr 1; ring
    calc lc0 / 2 ^ d * Y ^ (2 * (ζ / 4) - s) * R ^ (d - 1)
        ≤ lc0 / 2 ^ d * Y ^ (2 * (ζ / 4) - s) * (2 ^ d * N ^ (10 * ε * d)) :=
          mul_le_mul_of_nonneg_left hRd (by positivity)
      _ = lc0 * (Y ^ (2 * (ζ / 4) - s) * Y ^ (10 * ε * d * ζ)) := by
          rw [hNY]; field_simp
      _ = lc0 * Y ^ (2 * (ζ / 4) - s + 10 * ε * d * ζ) := by rw [Real.rpow_add hY0]
      _ ≤ lc0 * Y ^ (δ - s) := by
          apply mul_le_mul_of_nonneg_left _ hlc0.le
          exact Real.rpow_le_rpow_of_exponent_le hY (by linarith)
      _ ≤ _ := hA

end GelfondSarnak.PisotNumeration

namespace GelfondSarnak.PisotNumeration

theorem csmp4_le_rpow_of {T Y a : ℝ} (hT : 0 ≤ T) (ha : 0 < a) (hY : T ^ (1 / a) ≤ Y) :
    T ≤ Y ^ a := by
  have h1 : (T ^ (1 / a)) ^ a = T := by
    rw [← Real.rpow_mul hT, one_div, inv_mul_cancel₀ ha.ne', Real.rpow_one]
  rw [← h1]
  exact Real.rpow_le_rpow (Real.rpow_nonneg hT _) hY ha.le

theorem csmp4_Qneg {Y N Q β ζ ε cw : ℝ} (hY : 1 ≤ Y) (hN : N = Y ^ ζ) (hζ : 0 ≤ ζ)
    (hε : 0 ≤ ε) (hQ0 : 0 < Q) (hNQ : N ^ ε ≤ β * Q) (hβ : 0 < β) (hcw : 0 ≤ cw) :
    Q ^ (-cw) ≤ β ^ cw * Y ^ (-(ζ * ε * cw)) := by
  have hY0 : 0 < Y := by linarith
  have hN0 : 0 < N := by rw [hN]; exact Real.rpow_pos_of_pos hY0 _
  have hNe : 0 < N ^ ε := Real.rpow_pos_of_pos hN0 _
  have h1 : N ^ ε / β ≤ Q := by rw [div_le_iff₀ hβ]; linarith
  have h2 : Q ^ (-cw) ≤ (N ^ ε / β) ^ (-cw) :=
    Real.rpow_le_rpow_of_nonpos (div_pos hNe hβ) h1 (by linarith)
  have h3 : (N ^ ε / β) ^ (-cw) = β ^ cw * Y ^ (-(ζ * ε * cw)) := by
    rw [Real.div_rpow hNe.le hβ.le, Real.rpow_neg hβ.le, div_inv_eq_mul, hN,
      ← Real.rpow_mul hY0.le, ← Real.rpow_mul hY0.le, mul_comm]
    congr 2; ring
  exact h2.trans h3.le

theorem csmp4_Rpow {R Q N Y ε ζ : ℝ} {d : ℕ} (hR0 : 0 ≤ R) (hR : R ≤ 2 * Q ^ 10)
    (hQ0 : 0 ≤ Q) (hQ : Q ≤ N ^ ε) (hY0 : 0 ≤ Y) (hN : N = Y ^ ζ) :
    R ^ d ≤ 2 ^ d * Y ^ (10 * ε * d * ζ) := by
  have hN0 : 0 ≤ N := by rw [hN]; exact Real.rpow_nonneg hY0 _
  calc R ^ d ≤ (2 * Q ^ 10) ^ d := pow_le_pow_left₀ hR0 hR _
    _ = 2 ^ d * Q ^ (10 * d) := by rw [mul_pow, ← pow_mul]
    _ ≤ 2 ^ d * (N ^ ε) ^ (10 * d) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hQ0 hQ _) (by positivity)
    _ = 2 ^ d * Y ^ (10 * ε * d * ζ) := by
        rw [← Real.rpow_mul_natCast hN0, hN, ← Real.rpow_mul hY0]
        congr 2; push_cast; ring

end GelfondSarnak.PisotNumeration
