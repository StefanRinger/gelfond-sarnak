import GelfondSarnak.PisotNumeration.COstSTypeIc

/-!
# Ostrowski sampling: the elementary error estimates of Type I

Paper, proof of Proposition `c:ostrowski-sampling`, Type I: the real-number estimates behind
the error terms of one long box `[A₀, A₀ + L)`, `Y^{1-c'} ≤ L ≤ Y`, with `N = Y^ζ`, `Q = N^ε`:

* `costs_D_bound`: the high-word ratio `(D + q_{L_p})/q_{L_p-1} ≪ Q Y^{1/100}`;
* `costs_Z_bound`: the window `Z = ⌊N²⌋ + B_p U T ≪ Y^{2τ+2ζ}` and `T ≤ N`;
* `costs_tc_err`: the high-word error `W · #TC / Y ≪ Y^{-ζε}`;
* `costs_up_bound`, `costs_low_bound`: the two scale conditions of the grid count;
* `costs_small_pows`: `N^{-2}, Y^{-1} ≤ Y^{-ζε}`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open GelfondSarnak.PisotNumeration

/-- The high-word ratio. -/
theorem costs_D_bound {Dm q0 q1 Q QJ Tst Xs Y CR5 A : ℝ} (hA : 0 ≤ A) (hQJ : 0 < QJ)
    (hq0 : QJ / (A + 1) ≤ q0) (hq1 : q1 ≤ (A + 1) * q0) (hT : Tst ≤ QJ * Q)
    (hTst : Tst = Xs * Y ^ (-(1 / 100 : ℝ))) (hY1 : 1 ≤ Y) (hQ1 : 1 ≤ Q)
    (hDm : Dm ≤ CR5 * Xs) (hCR5 : 0 ≤ CR5) :
    (Dm + q1) / q0 ≤ (CR5 * (A + 1) + A + 1) * Q * Y ^ (1 / 100 : ℝ) := by
  have hA1 : 0 < A + 1 := by linarith
  have hq0p : 0 < q0 := lt_of_lt_of_le (div_pos hQJ hA1) hq0
  have hY0 : 0 < Y := by linarith
  have hYp : 0 < Y ^ (1 / 100 : ℝ) := Real.rpow_pos_of_pos hY0 _
  have hYinv : Y ^ (-(1 / 100 : ℝ)) * Y ^ (1 / 100 : ℝ) = 1 := by
    rw [← Real.rpow_add hY0]; norm_num
  have hY1' : 1 ≤ Y ^ (1 / 100 : ℝ) := Real.one_le_rpow hY1 (by norm_num)
  have hXs' : Xs ≤ QJ * Q * Y ^ (1 / 100 : ℝ) := by
    have : Xs = Tst * Y ^ (1 / 100 : ℝ) := by rw [hTst, mul_assoc, hYinv, mul_one]
    rw [this]; exact mul_le_mul_of_nonneg_right hT hYp.le
  have hQJq : QJ ≤ (A + 1) * q0 := by rwa [div_le_iff₀ hA1, mul_comm] at hq0
  have hQ0 : 0 ≤ Q := by linarith
  have h1 : Dm / q0 ≤ CR5 * (A + 1) * Q * Y ^ (1 / 100 : ℝ) := by
    rw [div_le_iff₀ hq0p]
    calc Dm ≤ CR5 * Xs := hDm
      _ ≤ CR5 * (QJ * Q * Y ^ (1 / 100 : ℝ)) := mul_le_mul_of_nonneg_left hXs' hCR5
      _ ≤ CR5 * ((A + 1) * q0 * Q * Y ^ (1 / 100 : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ hCR5
          apply mul_le_mul_of_nonneg_right _ hYp.le
          exact mul_le_mul_of_nonneg_right hQJq hQ0
      _ = CR5 * (A + 1) * Q * Y ^ (1 / 100 : ℝ) * q0 := by ring
  have h2 : q1 / q0 ≤ A + 1 := by rw [div_le_iff₀ hq0p]; linarith
  have hQY : 1 ≤ Q * Y ^ (1 / 100 : ℝ) := one_le_mul_of_one_le_of_one_le hQ1 hY1'
  have h3 : A + 1 ≤ (A + 1) * (Q * Y ^ (1 / 100 : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hQY hA1.le; linarith
  rw [add_div]
  calc Dm / q0 + q1 / q0 ≤ CR5 * (A + 1) * Q * Y ^ (1 / 100 : ℝ) +
        (A + 1) * (Q * Y ^ (1 / 100 : ℝ)) := by linarith
    _ = (CR5 * (A + 1) + A + 1) * Q * Y ^ (1 / 100 : ℝ) := by ring

/-- The window `Z = ⌊N²⌋ + B_p U T` and `T ≤ N`. -/
theorem costs_Z_bound {Y ζ ε τ : ℝ} (Bp : ℕ) (hY1 : 1 ≤ Y) (hζ : 0 < ζ) (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 100000) (hτ : 0 ≤ τ) (eT : 2 * Y ^ (ζ / 10) ≤ Y ^ ζ) :
    ((⌊(Y ^ ζ) ^ 2⌋₊ + Bp * ⌊Y ^ (2 * τ)⌋₊ * costlT ε (Y ^ ζ) : ℕ) : ℝ) ≤
        (1 + Bp) * Y ^ (2 * τ + 2 * ζ) ∧ (costlT ε (Y ^ ζ) : ℝ) ≤ Y ^ ζ := by
  have hY0 : 0 < Y := by linarith
  have hT : (costlT ε (Y ^ ζ) : ℝ) ≤ Y ^ ζ := by
    unfold costlT costcT costlQ
    have hq : ((Y ^ ζ) ^ ε) ^ (10000 : ℝ) = Y ^ (ζ * ε * 10000) := by
      rw [← Real.rpow_mul hY0.le, ← Real.rpow_mul hY0.le]
    have h1 : Y ^ (ζ * ε * 10000) ≤ Y ^ (ζ / 10) :=
      Real.rpow_le_rpow_of_exponent_le hY1 (by nlinarith)
    have h2 : 1 ≤ Y ^ (ζ / 10) := Real.one_le_rpow hY1 (by positivity)
    have h3 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ ((Y ^ ζ) ^ ε) ^ (10000 : ℝ) by positivity)
    rw [hq] at h3 ⊢
    linarith
  refine ⟨?_, hT⟩
  have hN2 : (⌊(Y ^ ζ) ^ 2⌋₊ : ℝ) ≤ Y ^ (2 * ζ) := by
    refine (Nat.floor_le (by positivity)).trans (le_of_eq ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; ring_nf
  have hU : (⌊Y ^ (2 * τ)⌋₊ : ℝ) ≤ Y ^ (2 * τ) := Nat.floor_le (by positivity)
  have hτ1 : 1 ≤ Y ^ (2 * τ) := Real.one_le_rpow hY1 (by positivity)
  have hζ1 : Y ^ ζ ≤ Y ^ (2 * ζ) := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
  have hsplit : Y ^ (2 * τ + 2 * ζ) = Y ^ (2 * τ) * Y ^ (2 * ζ) := Real.rpow_add hY0 _ _
  have hB : (0 : ℝ) ≤ Bp := Nat.cast_nonneg _
  push_cast
  rw [hsplit]
  have e1 : (Bp : ℝ) * ⌊Y ^ (2 * τ)⌋₊ * (costlT ε (Y ^ ζ) : ℝ) ≤
      Bp * Y ^ (2 * τ) * Y ^ (2 * ζ) := by
    have : (⌊Y ^ (2 * τ)⌋₊ : ℝ) * (costlT ε (Y ^ ζ) : ℝ) ≤ Y ^ (2 * τ) * Y ^ (2 * ζ) :=
      mul_le_mul hU (hT.trans hζ1) (Nat.cast_nonneg _) (by positivity)
    calc (Bp : ℝ) * ⌊Y ^ (2 * τ)⌋₊ * (costlT ε (Y ^ ζ) : ℝ) =
          Bp * ((⌊Y ^ (2 * τ)⌋₊ : ℝ) * (costlT ε (Y ^ ζ) : ℝ)) := by ring
      _ ≤ Bp * (Y ^ (2 * τ) * Y ^ (2 * ζ)) := mul_le_mul_of_nonneg_left this hB
      _ = Bp * Y ^ (2 * τ) * Y ^ (2 * ζ) := by ring
  have e2 : Y ^ (2 * ζ) ≤ Y ^ (2 * τ) * Y ^ (2 * ζ) := by
    have := mul_le_mul_of_nonneg_right hτ1 (show 0 ≤ Y ^ (2 * ζ) by positivity); linarith
  nlinarith

/-- The high-word error. -/
theorem costs_tc_err {Y W TC Z D nS Bp cD ζ ε τ Kw : ℝ} (hY1 : 1 ≤ Y) (hζ : 0 < ζ)
    (hε1 : ε ≤ 1 / 2) (hKw : ζ * (Kw + 3) ≤ τ) (hτ : τ ≤ 1 / 200) (hW : W ≤ Y ^ (ζ * Kw))
    (hTC0 : 0 ≤ TC) (hTC : TC ≤ nS * (Z * D)) (hnS : 0 ≤ nS) (hZ0 : 0 ≤ Z)
    (hZ : Z ≤ (1 + Bp) * Y ^ (2 * τ + 2 * ζ)) (hD0 : 0 ≤ D)
    (hD : D ≤ cD * Y ^ (ζ * ε) * Y ^ (1 / 100 : ℝ)) (hBp : 0 ≤ Bp) (hcD : 0 ≤ cD) :
    W * TC / Y ≤ nS * (1 + Bp) * cD * Y ^ (-(ζ * ε)) := by
  have hY0 : 0 < Y := by linarith
  have hTC' : TC ≤ nS * ((1 + Bp) * Y ^ (2 * τ + 2 * ζ) *
      (cD * Y ^ (ζ * ε) * Y ^ (1 / 100 : ℝ))) :=
    hTC.trans (mul_le_mul_of_nonneg_left (mul_le_mul hZ hD hD0 (by positivity)) hnS)
  have key : Y ^ (ζ * Kw) * (Y ^ (2 * τ + 2 * ζ) * (Y ^ (ζ * ε) * Y ^ (1 / 100 : ℝ))) / Y ≤
      Y ^ (-(ζ * ε)) := by
    rw [← Real.rpow_add hY0, ← Real.rpow_add hY0, ← Real.rpow_add hY0, div_eq_mul_inv,
      ← Real.rpow_neg_one Y, ← Real.rpow_add hY0]
    apply Real.rpow_le_rpow_of_exponent_le hY1
    have : ζ * ε ≤ ζ * (1 / 2) := mul_le_mul_of_nonneg_left hε1 hζ.le
    nlinarith
  calc W * TC / Y ≤ Y ^ (ζ * Kw) * (nS * ((1 + Bp) * Y ^ (2 * τ + 2 * ζ) *
        (cD * Y ^ (ζ * ε) * Y ^ (1 / 100 : ℝ)))) / Y := by
        apply div_le_div_of_nonneg_right _ hY0.le
        exact mul_le_mul hW hTC' hTC0 (by positivity)
    _ = nS * (1 + Bp) * cD *
        (Y ^ (ζ * Kw) * (Y ^ (2 * τ + 2 * ζ) * (Y ^ (ζ * ε) * Y ^ (1 / 100 : ℝ))) / Y) := by
        ring
    _ ≤ nS * (1 + Bp) * cD * Y ^ (-(ζ * ε)) :=
        mul_le_mul_of_nonneg_left key (by positivity)

/-- The upper scale condition of the grid count. -/
theorem costs_up_bound {Y L R Ca ζ ε : ℝ} {H : ℕ} (hY1 : 1 ≤ Y) (hL1 : 1 ≤ L) (hLY : L ≤ Y)
    (hζ : 0 < ζ) (hε : 0 < ε) (hεH : 1 ≤ ε * H) (hR0 : 0 ≤ R)
    (hR : R ≤ 2 * (Y ^ (ζ * ε)) ^ (5 : ℕ)) (hCa : 0 ≤ Ca)
    (eup : Ca * Y ^ (ζ * (5 * ε + 1 / 1000)) ≤ Y ^ (ζ / 2)) :
    R * (Ca * (Y ^ ζ) ^ (1 / 1000 : ℝ)) ≤
      4 * (Y ^ (ζ * ε)) ^ (H + 1) * L ^ (-(ζ / 2)) := by
  have hY0 : 0 < Y := by linarith
  have hL0 : 0 < L := by linarith
  have e5 : (Y ^ (ζ * ε)) ^ (5 : ℕ) = Y ^ (ζ * ε * 5) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
  have eH : (Y ^ (ζ * ε)) ^ (H + 1) = Y ^ (ζ * ε * ((H : ℝ) + 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; push_cast; ring_nf
  have eN : (Y ^ ζ) ^ (1 / 1000 : ℝ) = Y ^ (ζ * (1 / 1000)) := by rw [← Real.rpow_mul hY0.le]
  have hl : R * (Ca * (Y ^ ζ) ^ (1 / 1000 : ℝ)) ≤ 2 * Y ^ (ζ / 2) := by
    rw [eN]
    calc R * (Ca * Y ^ (ζ * (1 / 1000))) ≤ 2 * Y ^ (ζ * ε * 5) * (Ca * Y ^ (ζ * (1 / 1000))) := by
          rw [← e5]; exact mul_le_mul_of_nonneg_right hR (by positivity)
      _ = 2 * (Ca * (Y ^ (ζ * ε * 5) * Y ^ (ζ * (1 / 1000)))) := by ring
      _ = 2 * (Ca * Y ^ (ζ * (5 * ε + 1 / 1000))) := by
          rw [← Real.rpow_add hY0]; ring_nf
      _ ≤ 2 * Y ^ (ζ / 2) := by linarith
  have hr1 : Y ^ ζ ≤ (Y ^ (ζ * ε)) ^ (H + 1) := by
    rw [eH]; apply Real.rpow_le_rpow_of_exponent_le hY1; nlinarith
  have hr2 : Y ^ (-(ζ / 2)) ≤ L ^ (-(ζ / 2)) :=
    Real.rpow_le_rpow_of_nonpos hL0 hLY (by linarith)
  have hr3 : Y ^ ζ * Y ^ (-(ζ / 2)) = Y ^ (ζ / 2) := by rw [← Real.rpow_add hY0]; ring_nf
  have : Y ^ ζ * Y ^ (-(ζ / 2)) ≤ (Y ^ (ζ * ε)) ^ (H + 1) * L ^ (-(ζ / 2)) :=
    mul_le_mul hr1 hr2 (by positivity) (by positivity)
  have hYz : 0 ≤ Y ^ (ζ / 2) := by positivity
  nlinarith

/-- The lower scale condition of the grid count. -/
theorem costs_low_bound {Y L R QJ Tst ζ ε c' Ap Bp : ℝ} {s : ℕ} (hY1 : 1 ≤ Y)
    (hL : Y ^ (1 - c') ≤ L) (hc' : 0 ≤ 1 - c') (hsζ : ζ / 2 ≤ s) (hR0 : 0 ≤ R)
    (hR : R ≤ 2 * (Y ^ (ζ * ε)) ^ (5 : ℕ)) (hQJ0 : 0 ≤ QJ) (hQJ : QJ ≤ Tst)
    (hTst : Tst ≤ Y ^ (ζ / 1000 + s + -(1 / 100))) (hAp : 0 ≤ Ap) (hBp : 0 ≤ Bp)
    (elow : 2 * Ap * Bp * Y ^ (ζ * (5 * ε + 1 / 1000) + s - 1 / 100) ≤
      Y ^ ((1 - c') * (s - ζ / 2))) :
    Ap * QJ * R * Bp ≤ L ^ ((s : ℝ) - ζ / 2) := by
  have hY0 : 0 < Y := by linarith
  have e5 : (Y ^ (ζ * ε)) ^ (5 : ℕ) = Y ^ (ζ * ε * 5) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
  have h1 : Ap * QJ * R * Bp ≤ Ap * Y ^ (ζ / 1000 + s + -(1 / 100)) *
      (2 * Y ^ (ζ * ε * 5)) * Bp := by
    rw [← e5]
    apply mul_le_mul_of_nonneg_right _ hBp
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hQJ.trans hTst) hAp) hR hR0 (by positivity)
  have h2 : Ap * Y ^ (ζ / 1000 + s + -(1 / 100)) * (2 * Y ^ (ζ * ε * 5)) * Bp =
      2 * Ap * Bp * Y ^ (ζ * (5 * ε + 1 / 1000) + s - 1 / 100) := by
    have : Y ^ (ζ * (5 * ε + 1 / 1000) + s - 1 / 100) =
        Y ^ (ζ / 1000 + s + -(1 / 100)) * Y ^ (ζ * ε * 5) := by
      rw [← Real.rpow_add hY0]; ring_nf
    rw [this]; ring
  have h3 : Y ^ ((1 - c') * (s - ζ / 2)) ≤ L ^ ((s : ℝ) - ζ / 2) := by
    rw [Real.rpow_mul hY0.le]
    exact Real.rpow_le_rpow (by positivity) hL (by linarith)
  linarith

/-- `N^{-2} ≤ Y^{-ζε}` and `1/Y ≤ Y^{-ζε}`. -/
theorem costs_small_pows {Y ζ ε : ℝ} (hY1 : 1 ≤ Y) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hε : 0 < ε)
    (hε1 : ε ≤ 1) :
    (Y ^ ζ) ^ (-2 : ℝ) ≤ Y ^ (-(ζ * ε)) ∧ 1 / Y ≤ Y ^ (-(ζ * ε)) := by
  have hY0 : 0 < Y := by linarith
  have hζε : ζ * ε ≤ ζ := by nlinarith
  constructor
  · rw [← Real.rpow_mul hY0.le]
    exact Real.rpow_le_rpow_of_exponent_le hY1 (by nlinarith)
  · rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hY1 (by nlinarith)

end GelfondSarnak.PisotNumeration.COst
