import GelfondSarnak.LocalLaws.OstSmallArcC

/-!
# (cllt:o-small), the size conditions and the large arc

Paper, `cllt:o-llt`, proof, Paragraph "Completion of the local law": "Choose `A` so large that
for `A√(log L/L) ≤ |t| ≤ 1/(2d)` both the bound `L^7 X^{−cd²t²}` and the Gaussian
`exp(−2π²V_Lt²)` are `O(L^{−5})`. Such a choice follows from `V_L, log X ≫ L` and extends
(cllt:o-small) as stated."

* `ost_small_eventually`: the size conditions on `T = K√(log L/L)` for large `L`;
* `ost_large_arc`: the large-arc bound from (cllt:o-phibound).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory
open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst

/-- The size conditions on `T = K√(log L/L)`. -/
theorem ost_small_eventually {K CF τ : ℝ} (hK : 1 ≤ K) (hτ : 0 < τ) (hCF : 0 ≤ CF) {d : ℕ}
    (hd : 1 ≤ d) (L₂ : ℕ) :
    ∃ L₁ : ℕ, ∀ L : ℕ, L₁ ≤ L → L₂ ≤ L ∧ 2 ≤ L ∧ 1 ≤ Real.log L ∧
      K * Real.sqrt (Real.log L / L) ≤ 1 / (2 * (d : ℝ)) ∧
      2 * Real.pi * (K * Real.sqrt (Real.log L / L)) < τ ∧
      ∀ t : ℝ, |t| ≤ K * Real.sqrt (Real.log L / L) → CF * L * (2 * Real.pi * |t|) ^ 3 ≤ 1 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hK0 : 0 < K := by linarith
  set B := CF * (2 * Real.pi * K) ^ 3 + 1 with hB
  have hB1 : 1 ≤ B := by have : 0 ≤ CF * (2 * Real.pi * K) ^ 3 := by positivity
                         linarith
  set η := min (1 / (2 * d * K)) (min (τ / (4 * Real.pi * K)) (1 / B)) with hη
  have hη0 : 0 < η := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  set y₀ := max 1 (24 / η ^ 2)
  refine ⟨max L₂ (⌈Real.exp y₀⌉₊ + 3), fun L hL => ?_⟩
  have hL2' : L₂ ≤ L := le_trans (le_max_left _ _) hL
  have hL3 : ⌈Real.exp y₀⌉₊ + 3 ≤ L := le_trans (le_max_right _ _) hL
  have hLe : Real.exp y₀ ≤ L := by
    have := Nat.le_ceil (Real.exp y₀)
    have h2 : ((⌈Real.exp y₀⌉₊ : ℕ) : ℝ) ≤ L := by exact_mod_cast (by omega : ⌈Real.exp y₀⌉₊ ≤ L)
    linarith
  have hL0 : (0 : ℝ) < L := lt_of_lt_of_le (Real.exp_pos _) hLe
  have hy : y₀ ≤ Real.log L := by rw [Real.le_log_iff_exp_le hL0]; exact hLe
  set y := Real.log L
  have hy1 : 1 ≤ y := le_trans (le_max_left _ _) hy
  have hyη : 24 / η ^ 2 ≤ y := le_trans (le_max_right _ _) hy
  have hLy : (L : ℝ) = Real.exp y := (Real.exp_log hL0).symm
  -- `y³/L ≤ η²`
  have h3 : y ^ 3 / L ≤ η ^ 2 := by
    have he := Real.pow_div_factorial_le_exp (x := y) (by linarith) 4
    have hf : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [hf] at he
    rw [div_le_iff₀ hL0, hLy]
    have h1 : 24 ≤ η ^ 2 * y := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < η ^ 2)).mp hyη; linarith
    have h2 : y ^ 4 / 24 ≤ Real.exp y := he
    have hy3 : (0 : ℝ) ≤ y ^ 3 := pow_nonneg (by linarith) 3
    have : 24 * y ^ 3 ≤ η ^ 2 * y * y ^ 3 := mul_le_mul_of_nonneg_right h1 hy3
    nlinarith
  have hyL : y / L ≤ η ^ 2 := by
    have : y / L ≤ y ^ 3 / L := by
      apply div_le_div_of_nonneg_right _ hL0.le
      have : y ≤ y ^ 3 := by
        calc y = y ^ 1 := (pow_one y).symm
          _ ≤ y ^ 3 := pow_le_pow_right₀ hy1 (by norm_num)
      exact this
    linarith
  have hsq : Real.sqrt (y / L) ≤ η := by
    rw [show η = Real.sqrt (η ^ 2) by rw [Real.sqrt_sq hη0.le]]
    exact Real.sqrt_le_sqrt hyL
  -- `y √(y/L) ≤ η`
  have hsq3 : y * Real.sqrt (y / L) ≤ η := by
    have h0 : 0 ≤ y * Real.sqrt (y / L) := by positivity
    have hsq' : (y * Real.sqrt (y / L)) ^ 2 = y ^ 3 / L := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    nlinarith [sq_nonneg (y * Real.sqrt (y / L) - η)]
  have hηa : η ≤ 1 / (2 * d * K) := min_le_left _ _
  have hηb : η ≤ τ / (4 * Real.pi * K) := le_trans (min_le_right _ _) (min_le_left _ _)
  have hηc : η ≤ 1 / B := le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨hL2', by omega, hy1, ?_, ?_, fun t ht => ?_⟩
  · calc K * Real.sqrt (y / L) ≤ K * (1 / (2 * d * K)) :=
          mul_le_mul_of_nonneg_left (hsq.trans hηa) hK0.le
      _ = 1 / (2 * (d : ℝ)) := by field_simp
  · calc 2 * Real.pi * (K * Real.sqrt (y / L)) ≤ 2 * Real.pi * (K * (τ / (4 * Real.pi * K))) := by
          gcongr; exact hsq.trans hηb
      _ = τ / 2 := by field_simp; ring
      _ < τ := by linarith
  · have ht0 : 0 ≤ |t| := abs_nonneg _
    have hT := ht
    have hsqrt0 : 0 ≤ Real.sqrt (y / L) := Real.sqrt_nonneg _
    have hcube : (L : ℝ) * |t| ^ 3 ≤ K ^ 3 * (y * Real.sqrt (y / L)) := by
      have h1 : |t| ^ 3 ≤ (K * Real.sqrt (y / L)) ^ 3 := pow_le_pow_left₀ ht0 hT 3
      have h2 : (K * Real.sqrt (y / L)) ^ 3 = K ^ 3 * (y / L) * Real.sqrt (y / L) := by
        have : Real.sqrt (y / L) ^ 2 = y / L := Real.sq_sqrt (by positivity)
        calc (K * Real.sqrt (y / L)) ^ 3 = K ^ 3 * Real.sqrt (y / L) ^ 2 * Real.sqrt (y / L) := by
              ring
          _ = _ := by rw [this]
      rw [h2] at h1
      calc (L : ℝ) * |t| ^ 3 ≤ L * (K ^ 3 * (y / L) * Real.sqrt (y / L)) :=
            mul_le_mul_of_nonneg_left h1 hL0.le
        _ = K ^ 3 * (y * Real.sqrt (y / L)) := by field_simp
    calc CF * L * (2 * Real.pi * |t|) ^ 3 = CF * (2 * Real.pi) ^ 3 * (L * |t| ^ 3) := by ring
      _ ≤ CF * (2 * Real.pi) ^ 3 * (K ^ 3 * η) :=
          mul_le_mul_of_nonneg_left (hcube.trans (mul_le_mul_of_nonneg_left hsq3
            (pow_nonneg hK0.le 3))) (by positivity)
      _ = (CF * (2 * Real.pi * K) ^ 3) * η := by ring
      _ ≤ B * η := by gcongr; linarith
      _ ≤ B * (1 / B) := mul_le_mul_of_nonneg_left hηc (by linarith)
      _ = 1 := by field_simp

/-- The large arc `K√(log L/L) ≤ |t| ≤ 1/(2d)` from (cllt:o-phibound). -/
theorem ost_large_arc {X : ℝ} (hX : 3 ≤ X) {L : ℕ} {C₁' cφ Cφ cV K V M : ℝ} {d : ℕ}
    (hd : 1 ≤ d) (hy1 : 1 ≤ Real.log L) (hLX : (L : ℝ) ≤ C₁' * Real.log X) (hC₁' : 0 < C₁')
    (hcφ : 0 < cφ) (hcV : 0 < cV) (hV : cV * L ≤ V) (hK1 : 1 ≤ K)
    (hK12 : 12 * C₁' ≤ cφ * (d : ℝ) ^ 2 * K ^ 2) (hK5 : 5 ≤ 2 * Real.pi ^ 2 * cV * K ^ 2)
    {t : ℝ} (ht1 : K * Real.sqrt (Real.log L / L) ≤ |t|) (ht2 : |t| ≤ 1 / (2 * (d : ℝ)))
    (j : ℕ) {φ ρ : ℂ} (hρ : ‖ρ‖ ≤ 1)
    (hφ : ‖φ‖ ≤ Cφ * (L : ℝ) ^ 7 * X ^ (-(cφ * distZ ((d : ℝ) * ((j : ℝ) / d + t)) ^ 2))) :
    ‖φ - ρ * eR (M * t) * (Real.exp (-(2 * Real.pi ^ 2 * V * t ^ 2)) : ℂ)‖ ≤
      (|Cφ| + 1) * |t| := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hL0 : (0 : ℝ) < L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · rw [h] at hy1; simp at hy1; linarith
    · exact_mod_cast h
  set y := Real.log L
  have hLy : (L : ℝ) = Real.exp y := (Real.exp_log hL0).symm
  -- `distZ(d(j/d + t)) ≥ d|t|`
  have hdt : |(d : ℝ) * t| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos hd0]
    calc (d : ℝ) * |t| ≤ d * (1 / (2 * d)) := mul_le_mul_of_nonneg_left ht2 hd0.le
      _ = 1 / 2 := by field_simp
  have hdist : |(d : ℝ) * t| ≤ distZ ((d : ℝ) * ((j : ℝ) / d + t)) := by
    rw [show (d : ℝ) * ((j : ℝ) / d + t) = ((j : ℤ) : ℝ) + d * t by field_simp; push_cast; ring,
      ost_distZ_shift]
    exact ost_distZ_ge hdt
  -- `t² ≥ K² y/L`
  have ht2' : K ^ 2 * (y / L) ≤ t ^ 2 := by
    have h0 : 0 ≤ K * Real.sqrt (y / L) := by positivity
    have := pow_le_pow_left₀ h0 ht1 2
    rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs] at this
    exact this
  -- the phibound term
  have hlogX : (L : ℝ) / C₁' ≤ Real.log X := by rw [div_le_iff₀ hC₁']; linarith
  have hpow : X ^ (-(cφ * distZ ((d : ℝ) * ((j : ℝ) / d + t)) ^ 2)) ≤ Real.exp (-(12 * y)) := by
    have h1 : X ^ (-(cφ * distZ ((d : ℝ) * ((j : ℝ) / d + t)) ^ 2)) ≤
        X ^ (-(cφ * ((d : ℝ) * t) ^ 2)) := by
      apply Real.rpow_le_rpow_of_exponent_le hX1
      have : ((d : ℝ) * t) ^ 2 ≤ distZ ((d : ℝ) * ((j : ℝ) / d + t)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdist 2
      nlinarith
    refine h1.trans ?_
    rw [Real.rpow_def_of_pos hX0]
    apply Real.exp_le_exp.mpr
    -- `log X · c d²t² ≥ (L/C₁') c d² K² y/L = c d² K² y/C₁' ≥ 12y`
    have e1 : cφ * (d : ℝ) ^ 2 * (K ^ 2 * (y / L)) * (L / C₁') =
        cφ * (d : ℝ) ^ 2 * K ^ 2 * y / C₁' := by field_simp
    have e2 : 12 * y ≤ cφ * (d : ℝ) ^ 2 * K ^ 2 * y / C₁' := by
      rw [le_div_iff₀ hC₁']; nlinarith
    have e3 : cφ * (d : ℝ) ^ 2 * (K ^ 2 * (y / L)) * (L / C₁') ≤
        cφ * (d : ℝ) ^ 2 * t ^ 2 * Real.log X := by
      have hA : 0 ≤ cφ * (d : ℝ) ^ 2 := by positivity
      have h1 : cφ * (d : ℝ) ^ 2 * (K ^ 2 * (y / L)) ≤ cφ * (d : ℝ) ^ 2 * t ^ 2 :=
        mul_le_mul_of_nonneg_left ht2' hA
      calc cφ * (d : ℝ) ^ 2 * (K ^ 2 * (y / L)) * (L / C₁')
          ≤ cφ * (d : ℝ) ^ 2 * t ^ 2 * (L / C₁') :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ cφ * (d : ℝ) ^ 2 * t ^ 2 * Real.log X :=
            mul_le_mul_of_nonneg_left hlogX (by positivity)
    have : Real.log X * -(cφ * ((d : ℝ) * t) ^ 2) = -(cφ * (d : ℝ) ^ 2 * t ^ 2 * Real.log X) := by
      ring
    rw [this]
    linarith
  have hL7 : (L : ℝ) ^ 7 = Real.exp (7 * y) := by rw [hLy, ← Real.exp_nat_mul]; norm_num
  have hφ' : ‖φ‖ ≤ |Cφ| * Real.exp (-(5 * y)) := by
    refine hφ.trans ?_
    have h0 : 0 ≤ (L : ℝ) ^ 7 * X ^ (-(cφ * distZ ((d : ℝ) * ((j : ℝ) / d + t)) ^ 2)) := by
      positivity
    calc Cφ * (L : ℝ) ^ 7 * X ^ (-(cφ * distZ ((d : ℝ) * ((j : ℝ) / d + t)) ^ 2))
        = Cφ * ((L : ℝ) ^ 7 * X ^ (-(cφ * distZ ((d : ℝ) * ((j : ℝ) / d + t)) ^ 2))) := by ring
      _ ≤ |Cφ| * ((L : ℝ) ^ 7 * X ^ (-(cφ * distZ ((d : ℝ) * ((j : ℝ) / d + t)) ^ 2))) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) h0
      _ ≤ |Cφ| * (Real.exp (7 * y) * Real.exp (-(12 * y))) := by
          rw [hL7]; gcongr
      _ = |Cφ| * Real.exp (-(5 * y)) := by rw [← Real.exp_add]; ring_nf
  -- the Gaussian term
  have hG : ‖ρ * eR (M * t) * (Real.exp (-(2 * Real.pi ^ 2 * V * t ^ 2)) : ℂ)‖ ≤
      Real.exp (-(5 * y)) := by
    rw [norm_mul, norm_mul, ost_eR_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp (-(2 * Real.pi ^ 2 * V * t ^ 2)) ≤ Real.exp (-(5 * y)) := by
      apply Real.exp_le_exp.mpr
      have hVt : cV * L * (K ^ 2 * (y / L)) ≤ V * t ^ 2 :=
        mul_le_mul hV ht2' (by positivity) (le_trans (by positivity) hV)
      have e1 : cV * L * (K ^ 2 * (y / L)) = cV * K ^ 2 * y := by field_simp
      rw [e1] at hVt
      have h5 : 5 * y ≤ 2 * Real.pi ^ 2 * cV * K ^ 2 * y :=
        mul_le_mul_of_nonneg_right hK5 (by linarith)
      have hpi : (0 : ℝ) ≤ 2 * Real.pi ^ 2 := by positivity
      have h6 : 2 * Real.pi ^ 2 * (cV * K ^ 2 * y) ≤ 2 * Real.pi ^ 2 * (V * t ^ 2) :=
        mul_le_mul_of_nonneg_left hVt hpi
      linarith only [h5, h6]
    calc ‖ρ‖ * Real.exp (-(2 * Real.pi ^ 2 * V * t ^ 2)) ≤ 1 * Real.exp (-(5 * y)) :=
          mul_le_mul hρ h1 (Real.exp_pos _).le zero_le_one
      _ = _ := one_mul _
  -- `exp(−5y) ≤ |t|`
  have hsmall : Real.exp (-(5 * y)) ≤ |t| := by
    have h1 : Real.exp (-(5 * y)) ≤ Real.sqrt (1 / L) := by
      rw [show (1 : ℝ) / L = Real.exp (-y) by rw [hLy, Real.exp_neg]; ring,
        Real.sqrt_eq_rpow, ← Real.exp_mul]
      apply Real.exp_le_exp.mpr; linarith
    have h2 : Real.sqrt (1 / L) ≤ K * Real.sqrt (y / L) := by
      have : Real.sqrt (1 / L) ≤ Real.sqrt (y / L) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hy1 hL0.le)
      have h0 : 0 ≤ Real.sqrt (y / L) := Real.sqrt_nonneg _
      nlinarith
    linarith
  calc ‖φ - ρ * eR (M * t) * (Real.exp (-(2 * Real.pi ^ 2 * V * t ^ 2)) : ℂ)‖
      ≤ ‖φ‖ + ‖ρ * eR (M * t) * (Real.exp (-(2 * Real.pi ^ 2 * V * t ^ 2)) : ℂ)‖ :=
        norm_sub_le _ _
    _ ≤ |Cφ| * Real.exp (-(5 * y)) + Real.exp (-(5 * y)) := add_le_add hφ' hG
    _ = (|Cφ| + 1) * Real.exp (-(5 * y)) := by ring
    _ ≤ (|Cφ| + 1) * |t| := mul_le_mul_of_nonneg_left hsmall (by positivity)

end GelfondSarnak.LocalLaws
