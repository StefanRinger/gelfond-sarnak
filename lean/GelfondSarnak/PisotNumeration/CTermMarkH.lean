import GelfondSarnak.PisotNumeration.CTermMarkBand

/-!
# A band of trials gives the power saving `H^{−c₀}`

Paper, Lemma `c:marker-failure` (1), proof: for `H = β^w ≤ X^{1/(100(A+1))}` and a band of
`T ≍ w/G` separated levels in `[Aw, (A + 1)w]`, the count of `cterm_band_count` is
`O(XH^{−c₀})`: the main term `q^T ≤ H^{−c}` and the modes
`3^T(β^{−κh₀} + N^{−κ}) ≤ H^{log 3/(G log β) − Aκ} ≤ H^{−Aκ/2}` once `G ≥ 2log 3/(Aκ log β)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset Polynomial

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem cterm_floor_two_mul {X : ℝ} (hX : 1 ≤ X) : 1 ≤ ⌊2 * X⌋₊ ∧ X ≤ (⌊2 * X⌋₊ : ℝ) ∧
    (⌊2 * X⌋₊ : ℝ) ≤ 2 * X := by
  have h1 := Nat.lt_floor_add_one (2 * X)
  have h2 : (⌊2 * X⌋₊ : ℝ) ≤ 2 * X := Nat.floor_le (by linarith)
  refine ⟨?_, by linarith, h2⟩
  have : (1 : ℝ) < ⌊2 * X⌋₊ + 1 := by linarith
  exact_mod_cast (show (0 : ℝ) < ⌊2 * X⌋₊ by linarith)

/-- `t^y = exp(w log β · y)` for `t = β^w`. -/
theorem cterm_pow_rpow_eq (hβ : 1 < β) (w : ℕ) (y : ℝ) :
    ((β ^ w : ℝ)) ^ y = Real.exp (w * Real.log β * y) := by
  rw [Real.rpow_def_of_pos (pow_pos (by linarith) w), Real.log_pow]

/-- Paper: c:marker-failure (1), proof. A band of trials gives `O(XH^{−c₀})` failures. -/
theorem cterm_band_H (hβ : 1 < β) {P : Polynomial ℚ} (hPI : IntegerValued P)
    (hdeg : 1 ≤ P.natDegree) (hlc : 0 < P.leadingCoeff) {c : ℝ} (hc : 0 < c) {ε : ℝ}
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (p : Fin (dimP β) → ℝ) (A : ℕ) (hA : 1 ≤ A) :
    ∃ (G : ℕ) (c0 C : ℝ) (w0 : ℕ), 1 ≤ G ∧ 0 < c0 ∧ 0 < C ∧ ∀ w : ℕ, w0 ≤ w →
      ∀ X : ℝ, 1 ≤ X → β ^ w ≤ X ^ ((1 : ℝ) / (100 * ((A : ℝ) + 1))) →
      ∀ h0 T : ℕ, A * w ≤ h0 → h0 + G * T ≤ (A + 1) * w → w ≤ 6 * G * (T + 1) → ∀ b : ℤ,
        ((((Icc 1 ⌊2 * X⌋₊).filter fun n => ∀ i : Fin T, ¬ ∀ k,
            dZ (ctermY β (((intEval P n + b : ℤ) : ℝ) / c) (ctermLev h0 G i) k - p k) < ε).card :
              ℕ) : ℝ) ≤ C * X * (β ^ w : ℝ) ^ (-c0) := by
  obtain ⟨G0, q, C, μ', M', hG01, hq0, hq1, hC, hμ', hM', hcount⟩ :=
    cterm_band_count hβ hPI hdeg hlc hc hε hε2 p
  set κ := ctermKappa P.natDegree with hκ
  have hκ0 : 0 < κ := cterm_kappa_pos hdeg
  set ℓ := Real.log β with hℓ
  have hℓ0 : 0 < ℓ := Real.log_pos hβ
  have hβ0 : 0 < β := by linarith
  have hAr : (1 : ℝ) ≤ A := by exact_mod_cast hA
  set q' : ℝ := max q (1 / 2) with hq'
  have hq'0 : 0 < q' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hq'1 : q' < 1 := max_lt hq1 (by norm_num)
  have hqq' : q ≤ q' := le_max_left _ _
  have hlq : Real.log q' < 0 := Real.log_neg hq'0 hq'1
  obtain ⟨G, hGdef⟩ : ∃ G : ℕ, G = max G0 (⌈2 * Real.log 3 / (A * κ * ℓ)⌉₊ + 1) := ⟨_, rfl⟩
  have hGG0 : G0 ≤ G := hGdef ▸ le_max_left _ _
  have hG1 : 1 ≤ G := le_trans hG01 hGG0
  have hGr : (0 : ℝ) < G := by exact_mod_cast hG1
  have hG3 : Real.log 3 / G ≤ A * κ * ℓ / 2 := by
    have h1 : 2 * Real.log 3 / (A * κ * ℓ) ≤ G := by
      have := Nat.le_ceil (2 * Real.log 3 / (A * κ * ℓ))
      have h2 : ((⌈2 * Real.log 3 / (A * κ * ℓ)⌉₊ + 1 : ℕ) : ℝ) ≤ G := by
        rw [hGdef]; exact_mod_cast le_max_right _ _
      push_cast at h2; linarith
    have hAκℓ : 0 < A * κ * ℓ := by positivity
    rw [div_le_iff₀ hAκℓ] at h1
    rw [div_le_iff₀ hGr]
    linarith
  set c01 : ℝ := -Real.log q' / (6 * G * ℓ) with hc01
  have hc010 : 0 < c01 := by rw [hc01]; apply div_pos (by linarith); positivity
  set c0 : ℝ := min c01 (A * κ / 2) with hc0
  have hc00 : 0 < c0 := lt_min hc010 (by positivity)
  obtain ⟨w0, hw0⟩ : ∃ w0 : ℕ, w0 = ⌈(|Real.log μ'| + |Real.log (4 * P.natDegree.factorial * M')| +
      1) / ℓ⌉₊ := ⟨_, rfl⟩
  refine ⟨G, c0, 2 / q' + 4 * C, w0, hG1, hc00, by positivity,
    fun w hw X hX hHX h0 T hh0 hGT hTw b => ?_⟩
  obtain ⟨hN1, hXN, hN2⟩ := cterm_floor_two_mul hX
  set N := ⌊2 * X⌋₊ with hN
  have hNr0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hX0 : 0 < X := by linarith
  -- logarithms
  have hwℓ : (|Real.log μ'| + |Real.log (4 * P.natDegree.factorial * M')| + 1) ≤ w * ℓ := by
    have := Nat.le_ceil ((|Real.log μ'| + |Real.log (4 * P.natDegree.factorial * M')| + 1) / ℓ)
    rw [← hw0] at this
    have h2 : (w0 : ℝ) ≤ w := by exact_mod_cast hw
    rw [div_le_iff₀ hℓ0] at this
    have h3 : (w0 : ℝ) * ℓ ≤ w * ℓ := mul_le_mul_of_nonneg_right h2 hℓ0.le
    linarith only [this, h3]
  have hlogX : 100 * ((A : ℝ) + 1) * (w * ℓ) ≤ Real.log X := by
    have h1 := Real.log_le_log (by positivity) hHX
    rw [Real.log_pow, Real.log_rpow hX0] at h1
    have h100 : (0 : ℝ) < 100 * ((A : ℝ) + 1) := by positivity
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ h100] at h1
    linarith
  have hlogN : Real.log X ≤ Real.log N := Real.log_le_log hX0 hXN
  have hwℓ0 : 0 ≤ w * ℓ := by positivity
  -- the conditions of the band count
  have hcond1 : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ μ' * (β ^ (h0 + G * T))⁻¹ := by
    rw [Real.rpow_def_of_pos hNr0]
    have h1 : (β ^ (h0 + G * T))⁻¹ = Real.exp (-((h0 + G * T : ℕ) * ℓ)) := by
      rw [← Real.exp_log (pow_pos hβ0 _), ← Real.exp_neg, Real.log_pow]
    have h2 : ((h0 + G * T : ℕ) : ℝ) ≤ (A + 1) * w := by exact_mod_cast hGT
    have hμ'e : μ' = Real.exp (Real.log μ') := (Real.exp_log hμ').symm
    rw [h1, hμ'e, ← Real.exp_add, Real.exp_le_exp]
    have h3 : -Real.log μ' ≤ w * ℓ := by
      have := neg_abs_le (Real.log μ'); have := abs_nonneg (Real.log (4 * P.natDegree.factorial * M'))
      linarith
    have h4 : ((h0 + G * T : ℕ) : ℝ) * ℓ ≤ (A + 1) * w * ℓ := mul_le_mul_of_nonneg_right h2 hℓ0.le
    have h5 : (0 : ℝ) ≤ A * (w * ℓ) := by positivity
    linarith only [h3, h4, h5, hlogX, hlogN, hwℓ0]
  have hcond2 : M' * (β ^ h0)⁻¹ ≤ 1 / (4 * P.natDegree.factorial) := by
    have hF : (0 : ℝ) < 4 * P.natDegree.factorial := by positivity
    have h1 : (β ^ h0)⁻¹ = Real.exp (-(h0 * ℓ)) := by
      rw [← Real.exp_log (pow_pos hβ0 _), ← Real.exp_neg, Real.log_pow]
    have h2 : (w : ℝ) ≤ h0 := by
      have : w ≤ h0 := le_trans (Nat.le_mul_of_pos_left w hA) hh0
      exact_mod_cast this
    rw [h1, le_div_iff₀ hF]
    have hM'e : 4 * P.natDegree.factorial * M' =
        Real.exp (Real.log (4 * P.natDegree.factorial * M')) :=
      (Real.exp_log (by positivity)).symm
    calc M' * Real.exp (-(h0 * ℓ)) * (4 * P.natDegree.factorial) =
        (4 * P.natDegree.factorial * M') * Real.exp (-(h0 * ℓ)) := by ring
      _ = Real.exp (Real.log (4 * P.natDegree.factorial * M') + -(h0 * ℓ)) := by
          rw [Real.exp_add, ← hM'e]
      _ ≤ Real.exp 0 := by
          rw [Real.exp_le_exp]
          have h3 := le_abs_self (Real.log (4 * P.natDegree.factorial * M'))
          have h4 := abs_nonneg (Real.log μ')
          have h5 : (w : ℝ) * ℓ ≤ h0 * ℓ := mul_le_mul_of_nonneg_right h2 hℓ0.le
          linarith only [h3, h4, h5, hwℓ]
      _ = 1 := Real.exp_zero
  have hmain := hcount G hGG0 N hN1 h0 T hcond1 hcond2 b
  refine hmain.trans ?_
  -- the main term
  have hTr : (w : ℝ) / (6 * G) ≤ (T : ℝ) + 1 := by
    rw [div_le_iff₀ (by positivity)]
    have : (w : ℝ) ≤ 6 * G * (T + 1) := by exact_mod_cast hTw
    linarith
  have hq'T : q' ^ T ≤ 1 / q' * Real.exp (-(c01 * (w * ℓ))) := by
    have h1 : q' ^ (T + 1) = Real.exp (((T : ℝ) + 1) * Real.log q') := by
      rw [← Real.exp_log hq'0, ← Real.exp_nat_mul, Real.exp_log hq'0]; push_cast; ring_nf
    have h2 : ((T : ℝ) + 1) * Real.log q' ≤ (w : ℝ) / (6 * G) * Real.log q' :=
      mul_le_mul_of_nonpos_right hTr hlq.le
    have h3 : (w : ℝ) / (6 * G) * Real.log q' = -(c01 * (w * ℓ)) := by
      rw [hc01]; field_simp
    have h4 : q' ^ T = q' ^ (T + 1) / q' := by rw [pow_succ]; field_simp
    rw [h4, h1, div_eq_mul_inv, mul_comm, one_div]
    exact mul_le_mul_of_nonneg_left (by rw [← h3]; exact Real.exp_le_exp.2 h2) (by positivity)
  have hqT : q ^ T ≤ q' ^ T := pow_le_pow_left₀ hq0 hqq' T
  have hTw' : (T : ℝ) ≤ w / G := by
    rw [le_div_iff₀ hGr]
    have h1 : G * T ≤ w := by
      have : A * w + G * T ≤ (A + 1) * w := le_trans (by omega) hGT
      rw [add_mul, one_mul] at this; omega
    have : ((G * T : ℕ) : ℝ) ≤ w := by exact_mod_cast h1
    push_cast at this; linarith
  have h3T : (3 : ℝ) ^ T ≤ Real.exp (w * ℓ * (Real.log 3 / (G * ℓ))) := by
    rw [← Real.exp_log (show (0 : ℝ) < 3 by norm_num), ← Real.exp_nat_mul,
      Real.exp_log (show (0 : ℝ) < 3 by norm_num), Real.exp_le_exp]
    have : w * ℓ * (Real.log 3 / (G * ℓ)) = (w / G) * Real.log 3 := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_right hTw' (Real.log_nonneg (by norm_num))
  have hβκ : ((β ^ h0)⁻¹) ^ κ ≤ Real.exp (-(A * κ * (w * ℓ))) := by
    rw [Real.rpow_def_of_pos (inv_pos.2 (pow_pos hβ0 _)), Real.log_inv, Real.log_pow,
      Real.exp_le_exp]
    have h2 : ((A * w : ℕ) : ℝ) ≤ h0 := by exact_mod_cast hh0
    push_cast at h2
    have h3 : (A * w : ℝ) * ℓ * κ ≤ h0 * ℓ * κ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hℓ0.le) hκ0.le
    linarith only [h3]
  have hNκ : (N : ℝ) ^ (-κ) ≤ Real.exp (-(A * κ * (w * ℓ))) := by
    rw [Real.rpow_def_of_pos hNr0, Real.exp_le_exp]
    have h1 : (A : ℝ) * (w * ℓ) ≤ Real.log N := by
      have : (0 : ℝ) ≤ 100 * (w * ℓ) + 99 * (A * (w * ℓ)) := by positivity
      linarith only [hlogX, hlogN, this]
    have h2 := mul_le_mul_of_nonneg_left h1 hκ0.le
    linarith only [h2]
  have hsum : (3 : ℝ) ^ T * (((β ^ h0)⁻¹) ^ κ + (N : ℝ) ^ (-κ)) ≤
      2 * Real.exp (-(A * κ / 2 * (w * ℓ))) := by
    calc (3 : ℝ) ^ T * (((β ^ h0)⁻¹) ^ κ + (N : ℝ) ^ (-κ)) ≤
        Real.exp (w * ℓ * (Real.log 3 / (G * ℓ))) * (2 * Real.exp (-(A * κ * (w * ℓ)))) :=
          mul_le_mul h3T (by linarith) (by positivity) (by positivity)
      _ = 2 * Real.exp (w * ℓ * (Real.log 3 / (G * ℓ)) + -(A * κ * (w * ℓ))) := by
          rw [Real.exp_add]; ring
      _ ≤ 2 * Real.exp (-(A * κ / 2 * (w * ℓ))) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
          have : Real.log 3 / (G * ℓ) = Real.log 3 / G / ℓ := by field_simp
          rw [this]
          have h5 : Real.log 3 / G / ℓ ≤ A * κ / 2 := by
            rw [div_le_iff₀ hℓ0]; linarith
          have h6 := mul_le_mul_of_nonneg_left h5 hwℓ0
          linarith only [h6]
  -- assemble
  have hrw : (β ^ w : ℝ) ^ (-c0) = Real.exp (-(c0 * (w * ℓ))) := by
    rw [cterm_pow_rpow_eq hβ, ← hℓ]; ring_nf
  rw [hrw]
  have hE1 : Real.exp (-(c01 * (w * ℓ))) ≤ Real.exp (-(c0 * (w * ℓ))) := by
    rw [Real.exp_le_exp]
    have : c0 ≤ c01 := min_le_left _ _
    have := mul_le_mul_of_nonneg_right this hwℓ0
    linarith only [this]
  have hE2 : Real.exp (-(A * κ / 2 * (w * ℓ))) ≤ Real.exp (-(c0 * (w * ℓ))) := by
    rw [Real.exp_le_exp]
    have : c0 ≤ A * κ / 2 := min_le_right _ _
    have := mul_le_mul_of_nonneg_right this hwℓ0
    linarith only [this]
  have hEpos : 0 < Real.exp (-(c0 * (w * ℓ))) := Real.exp_pos _
  have hp1 : q ^ T * N ≤ 2 / q' * X * Real.exp (-(c0 * (w * ℓ))) := by
    calc q ^ T * N ≤ (1 / q' * Real.exp (-(c0 * (w * ℓ)))) * (2 * X) :=
          mul_le_mul (hqT.trans (hq'T.trans (mul_le_mul_of_nonneg_left hE1 (by positivity))))
            hN2 hNr0.le (by positivity)
      _ = 2 / q' * X * Real.exp (-(c0 * (w * ℓ))) := by ring
  have hp2 : (3 : ℝ) ^ T * (C * N * (((β ^ h0)⁻¹) ^ κ + (N : ℝ) ^ (-κ))) ≤
      4 * C * X * Real.exp (-(c0 * (w * ℓ))) := by
    calc (3 : ℝ) ^ T * (C * N * (((β ^ h0)⁻¹) ^ κ + (N : ℝ) ^ (-κ))) =
        C * N * ((3 : ℝ) ^ T * (((β ^ h0)⁻¹) ^ κ + (N : ℝ) ^ (-κ))) := by ring
      _ ≤ C * (2 * X) * (2 * Real.exp (-(c0 * (w * ℓ)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hN2 hC.le) (hsum.trans (by linarith))
            (by positivity) (by positivity)
      _ = 4 * C * X * Real.exp (-(c0 * (w * ℓ))) := by ring
  calc q ^ T * N + 3 ^ T * (C * N * (((β ^ h0)⁻¹) ^ κ + (N : ℝ) ^ (-κ))) ≤
      2 / q' * X * Real.exp (-(c0 * (w * ℓ))) + 4 * C * X * Real.exp (-(c0 * (w * ℓ))) :=
        add_le_add hp1 hp2
    _ = (2 / q' + 4 * C) * X * Real.exp (-(c0 * (w * ℓ))) := by ring

end GelfondSarnak.PisotNumeration
