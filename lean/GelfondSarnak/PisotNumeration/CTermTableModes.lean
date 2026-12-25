import GelfondSarnak.PisotNumeration.CTermModesSum
import GelfondSarnak.Pisot.ParamCount
import GelfondSarnak.GRH.PolynomialLogBudget

/-!
# Lemma `c:table-modes`

Paper, Lemma `c:table-modes`: the tables, constant off at most `H^C` hyperplanes on each class
modulo `T ≤ H^C`, may be replaced by their Haar averages in sums with the five standard weights,
with error `O(X log(2X)(H^{−6C} + H^{(s(d−1)+1)C'}X^{−η₀}))`, and at fixed `H` with error
`(O(H^{−6C}) + o(1))X`.

Both parts follow from `cterm_modes_global`: the smoothing coefficient is `O(H^{−6C})`, the
total majorant weight is `O(X log 2X)` (resp. `O(X)` by Chebyshev's bound), and the nonconstant
modes contribute `H^{E_M}X^{1−c₀}(1 + log 2X)^A ≪ H^{(m+1)C'}X^{1−c₀/2}`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Arithmetic Finset

theorem cterm_one_le_log_two_mul {X : ℝ} (hX : 2 ≤ X) : 1 ≤ Real.log (2 * X) := by
  have h1 : Real.exp 1 ≤ 2 * X := by
    have := Real.exp_one_lt_d9
    linarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (2 * X) := Real.log_le_log (Real.exp_pos 1) h1

/-- The logarithmic factor is absorbed by any power of `X`. -/
theorem cterm_log_pow_bound (A : ℕ) {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    ∃ CA : ℝ, 0 < CA ∧ ∀ X : ℝ, 2 ≤ X → (1 + Real.log (2 * X)) ^ A ≤ CA * X ^ b := by
  obtain ⟨C0, hC0, hlog⟩ := GRH.logarithm_power_le_const_rpow A b hb
  refine ⟨2 ^ A * C0 * 2, by positivity, fun X hX => ?_⟩
  have hX0 : 0 < X := by linarith
  have hl1 := cterm_one_le_log_two_mul hX
  have h1 : (1 + Real.log (2 * X)) ^ A ≤ (2 * Real.log (2 * X)) ^ A :=
    pow_le_pow_left₀ (by linarith) (by linarith) A
  have h2 := hlog (2 * X) (by linarith)
  have h3 : (2 * X) ^ b ≤ 2 * X ^ b := by
    rw [Real.mul_rpow (by norm_num) hX0.le]
    have : (2 : ℝ) ^ b ≤ 2 := by
      calc (2 : ℝ) ^ b ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hb1
        _ = 2 := Real.rpow_one 2
    have : 0 ≤ X ^ b := Real.rpow_nonneg hX0.le _
    nlinarith
  calc (1 + Real.log (2 * X)) ^ A ≤ (2 * Real.log (2 * X)) ^ A := h1
    _ = 2 ^ A * Real.log (2 * X) ^ A := mul_pow _ _ _
    _ ≤ 2 ^ A * (C0 * (2 * X) ^ b) := by gcongr
    _ ≤ 2 ^ A * (C0 * (2 * X ^ b)) := by gcongr
    _ = _ := by ring

theorem cterm_rpow_neg_nat {H : ℝ} (hH : 0 < H) (n : ℕ) :
    H ^ (-(n : ℝ)) = (H ^ n)⁻¹ := by
  rw [Real.rpow_neg hH.le, Real.rpow_natCast]

/-- Paper: c:table-modes. -/
theorem cTermTableModes_holds : CTermTableModes := by
  intro β _ _hβ hβZ s hs C hC
  have hd : 2 ≤ dimP β := two_le_dimP fun n h => hβZ n h.symm
  obtain ⟨Km, c0, cH, A, EM, ET, hKm, hc0, hc08, hcH, hET1, hEM, hglob⟩ :=
    cterm_modes_global (β := β) s hs hd C hC
  obtain ⟨m, hm⟩ : ∃ m, m = s * (dimP β - 1) := ⟨_, rfl⟩
  rw [← hm] at hEM ⊢
  obtain ⟨C', hC'⟩ : ∃ C' : ℕ, C' = 100 * (m + 1) * C + EM + 1 := ⟨_, rfl⟩
  obtain ⟨CA, hCA, hlogb⟩ := cterm_log_pow_bound A (b := c0 / 2) (by positivity) (by linarith)
  obtain ⟨K2, hK2⟩ : ∃ K2 : ℝ, K2 = 5 * Km * CA := ⟨_, rfl⟩
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 2 * cH + cH * (Real.log 4 + 4) + K2 := ⟨_, rfl⟩
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hK2pos : 0 < K2 := by rw [hK2]; positivity
  have hcH4 : 0 ≤ cH * (Real.log 4 + 4) := by positivity
  have hKa : 2 * cH ≤ K := by rw [hKdef]; linarith only [hcH4, hK2pos]
  have hKb : K2 ≤ K := by rw [hKdef]; linarith only [hcH4, hcH]
  have hKc : cH * (Real.log 4 + 4) ≤ K := by rw [hKdef]; linarith only [hK2pos, hcH]
  have hEMle' : EM ≤ (m + 1) * C' := by
    calc EM ≤ C' := by rw [hC']; omega
      _ ≤ (m + 1) * C' := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨C', c0 / 2, 1 / (8 * ET), K, by rw [hC']; omega, by positivity, by positivity, ?_, ?_⟩
  · -- the growing range
    intro X hX H hH hHX T hT hTH f hf1 hpiece weight lower upper hl hup
    have hX0 : 0 < X := by linarith only [hX]
    have hH0 : 0 < H := by linarith only [hH]
    have hH1 : 1 ≤ H := by linarith only [hH]
    have hETX : H ^ ET ≤ X ^ (1 / 8 : ℝ) := by
      have h1 : H ^ ET ≤ (X ^ (1 / (8 * ET : ℝ))) ^ ET := pow_le_pow_left₀ hH0.le hHX ET
      have e : 1 / (8 * (ET : ℝ)) * (ET : ℝ) = 1 / 8 := by
        have : (0 : ℝ) < ET := by exact_mod_cast hET1
        field_simp
      have e2 : (X ^ (1 / (8 * ET : ℝ))) ^ ET = X ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_natCast (X ^ (1 / (8 * ET : ℝ))) ET, ← Real.rpow_mul hX0.le, e]
      exact h1.trans_eq e2
    have hmain := hglob X H T hX hH hT hTH hETX f hf1 hpiece weight lower upper hl hup
    refine hmain.trans ?_
    have hlg := cterm_one_le_log_two_mul hX
    have hS := cterm_maj_sum_log (by linarith : (1 : ℝ) ≤ X) weight lower upper hl hup
    have hp6 : 0 < H ^ (6 * C) := by positivity
    have hneg : H ^ (-(6 * C : ℝ)) = (H ^ (6 * C))⁻¹ := by
      rw [show (6 * C : ℝ) = ((6 * C : ℕ) : ℝ) by push_cast; ring, cterm_rpow_neg_nat hH0]
    have hpowC : H ^ (((m + 1) * C' : ℕ) : ℝ) = H ^ ((m + 1) * C') := Real.rpow_natCast _ _
    rw [hneg, hpowC]
    have hEMle : H ^ EM ≤ H ^ ((m + 1) * C') := pow_le_pow_right₀ hH1 hEMle'
    -- the first term
    have hT1 : cH * (H ^ (6 * C))⁻¹ * ∑ n ∈ Icc lower upper, (cTermMaj weight).value n ≤
        2 * cH * (X * Real.log (2 * X)) * (H ^ (6 * C))⁻¹ := by
      have h1 : X * (1 + Real.log (2 * X)) ≤ 2 * (X * Real.log (2 * X)) := by
        have := mul_le_mul_of_nonneg_left hlg hX0.le
        linarith only [this]
      have h2 : 0 ≤ cH * (H ^ (6 * C))⁻¹ := by positivity
      calc cH * (H ^ (6 * C))⁻¹ * ∑ n ∈ Icc lower upper, (cTermMaj weight).value n ≤
          cH * (H ^ (6 * C))⁻¹ * (2 * (X * Real.log (2 * X))) :=
            mul_le_mul_of_nonneg_left (hS.trans h1) h2
        _ = _ := by ring
    -- the second term
    have hXc : X ^ (1 - c0) * X ^ (c0 / 2) = X * X ^ (-(c0 / 2)) := by
      rw [← Real.rpow_add hX0, show X * X ^ (-(c0 / 2)) = X ^ (1 : ℝ) * X ^ (-(c0 / 2)) by
        rw [Real.rpow_one], ← Real.rpow_add hX0]
      ring_nf
    have hT2 : 5 * (H ^ EM * (Km * X ^ (1 - c0) * (1 + Real.log (2 * X)) ^ A)) ≤
        K2 * (X * Real.log (2 * X)) * (H ^ ((m + 1) * C') * X ^ (-(c0 / 2))) := by
      have h1 := hlogb X hX
      have hxc : 0 ≤ X ^ (1 - c0) := Real.rpow_nonneg hX0.le _
      have hxn : 0 ≤ X ^ (-(c0 / 2)) := Real.rpow_nonneg hX0.le _
      calc 5 * (H ^ EM * (Km * X ^ (1 - c0) * (1 + Real.log (2 * X)) ^ A)) ≤
          5 * (H ^ ((m + 1) * C') * (Km * X ^ (1 - c0) * (CA * X ^ (c0 / 2)))) := by
            gcongr
        _ = K2 * (X * X ^ (-(c0 / 2))) * H ^ ((m + 1) * C') := by
            rw [hK2, ← hXc]; ring
        _ ≤ K2 * (X * Real.log (2 * X) * X ^ (-(c0 / 2))) * H ^ ((m + 1) * C') := by
            gcongr
            exact le_mul_of_one_le_right hX0.le hlg
        _ = _ := by ring
    have hXL : 0 ≤ X * Real.log (2 * X) := by positivity
    have hA : 0 ≤ (H ^ (6 * C))⁻¹ := by positivity
    have hB : 0 ≤ H ^ ((m + 1) * C') * X ^ (-(c0 / 2)) := by positivity
    calc _ ≤ 2 * cH * (X * Real.log (2 * X)) * (H ^ (6 * C))⁻¹ +
          K2 * (X * Real.log (2 * X)) * (H ^ ((m + 1) * C') * X ^ (-(c0 / 2))) :=
          add_le_add hT1 hT2
      _ ≤ K * (X * Real.log (2 * X)) * (H ^ (6 * C))⁻¹ +
          K * (X * Real.log (2 * X)) * (H ^ ((m + 1) * C') * X ^ (-(c0 / 2))) := by
          gcongr
      _ = _ := by ring
  · -- fixed `H`
    intro H hH T hT hTH η hη
    have hH0 : 0 < H := lt_of_lt_of_le (by norm_num) hH
    have hH1 : 1 ≤ H := le_trans (by norm_num) hH
    obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = K2 * H ^ EM := ⟨_, rfl⟩
    have hQ0 : 0 < Q := by rw [hQ]; positivity
    refine ⟨max (max 2 ((H ^ ET) ^ 8)) ((Q / η) ^ (2 / c0)), ?_⟩
    intro X hX f hf1 hpiece weight lower upper hl hup
    have hX2 : 2 ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
    have hX0 : 0 < X := by linarith only [hX2]
    have hX8 : (H ^ ET) ^ 8 ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
    have hXQ : (Q / η) ^ (2 / c0) ≤ X := (le_max_right _ _).trans hX
    have hETX : H ^ ET ≤ X ^ (1 / 8 : ℝ) := by
      have h1 : ((H ^ ET) ^ 8) ^ (1 / 8 : ℝ) ≤ X ^ (1 / 8 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hX8 (by norm_num)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show ((8 : ℕ) : ℝ) * (1 / 8) = 1 by
        norm_num, Real.rpow_one] at h1
    have hmain := hglob X H T hX2 hH hT hTH hETX f hf1 hpiece weight lower upper hl hup
    refine hmain.trans ?_
    have hS := cterm_maj_sum_cheb (by linarith : (1 : ℝ) ≤ X) weight lower upper hl hup
    have hneg : H ^ (-(6 * C : ℝ)) = (H ^ (6 * C))⁻¹ := by
      rw [show (6 * C : ℝ) = ((6 * C : ℕ) : ℝ) by push_cast; ring, cterm_rpow_neg_nat hH0]
    rw [hneg]
    have hT1 : cH * (H ^ (6 * C))⁻¹ * ∑ n ∈ Icc lower upper, (cTermMaj weight).value n ≤
        cH * (Real.log 4 + 4) * (H ^ (6 * C))⁻¹ * X := by
      have h2 : 0 ≤ cH * (H ^ (6 * C))⁻¹ := by positivity
      calc _ ≤ cH * (H ^ (6 * C))⁻¹ * ((Real.log 4 + 4) * X) := mul_le_mul_of_nonneg_left hS h2
        _ = _ := by ring
    -- the modes: `Q X^{−c₀/2} ≤ η`
    have hQX : Q / η ≤ X ^ (c0 / 2) := by
      have h1 : ((Q / η) ^ (2 / c0)) ^ (c0 / 2) ≤ X ^ (c0 / 2) :=
        Real.rpow_le_rpow (by positivity) hXQ (by positivity)
      rwa [← Real.rpow_mul (by positivity), show 2 / c0 * (c0 / 2) = 1 by field_simp,
        Real.rpow_one] at h1
    have hXc : X ^ (1 - c0) * X ^ (c0 / 2) = X / X ^ (c0 / 2) := by
      rw [eq_div_iff (Real.rpow_pos_of_pos hX0 _).ne', mul_assoc, ← Real.rpow_add hX0,
        ← Real.rpow_add hX0]
      ring_nf
      exact Real.rpow_one X
    have hT2 : 5 * (H ^ EM * (Km * X ^ (1 - c0) * (1 + Real.log (2 * X)) ^ A)) ≤ η * X := by
      have h1 := hlogb X hX2
      have hxc : 0 ≤ X ^ (1 - c0) := Real.rpow_nonneg hX0.le _
      have hxp : 0 < X ^ (c0 / 2) := Real.rpow_pos_of_pos hX0 _
      calc 5 * (H ^ EM * (Km * X ^ (1 - c0) * (1 + Real.log (2 * X)) ^ A)) ≤
          5 * (H ^ EM * (Km * X ^ (1 - c0) * (CA * X ^ (c0 / 2)))) := by gcongr
        _ = Q * (X / X ^ (c0 / 2)) := by rw [hQ, hK2, ← hXc]; ring
        _ ≤ η * X := by
            rw [mul_div_assoc', div_le_iff₀ hxp]
            rw [div_le_iff₀ hη] at hQX
            have := mul_le_mul_of_nonneg_right hQX hX0.le
            linarith only [this]
    have hA : 0 ≤ (H ^ (6 * C))⁻¹ := by positivity
    calc _ ≤ cH * (Real.log 4 + 4) * (H ^ (6 * C))⁻¹ * X + η * X := add_le_add hT1 hT2
      _ ≤ K * (H ^ (6 * C))⁻¹ * X + η * X := by gcongr
      _ = _ := by ring

end GelfondSarnak.PisotNumeration
