module

public import GelfondSarnak.Drawing.Upper.LeafBudgets

@[expose] public section

/-! # Uniform leaf Fourier budgets before the data and drawing laws are chosen -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Drawing

open Filter

/-- Paper: b:sp-inherit. The complete finite Weyl error pays normalization and twenty extra powers
at every prescribed leaf. -/
theorem eventual_leaf_weyl_error {s m : ℕ} (hs : 2 ≤ s) (K e : ℕ)
    (hm : m ≤ (K + s + 5) ^ s) :
    ∀ᶠ Q : ℝ in atTop, ∀ B : ℕ,
      Q ^ (2 * (Parameters.leafDifferenceExponent s K e : ℝ)) ≤ B →
      (s - 1 : ℕ) / (⌊Q ^ ((Parameters.leafDifferenceExponent s K e : ℝ) / (100 * s))⌋₊ : ℝ) +
        vdError (s - 1) ⌊Q ^ ((Parameters.leafDifferenceExponent s K e : ℝ) / (100 * s))⌋₊ B +
        1 / (2 * B * Q ^ (-(Parameters.leafDifferenceExponent s K e : ℝ))) ≤
          (Q ^ (-((upperLossPower m s (Parameters.leafExponent s K (e + 1)) : ℝ) + 20))) ^
            (2 ^ (s - 1)) := by
  let F : ℝ := Parameters.leafDifferenceExponent s K e
  let A : ℝ := upperLossPower m s (Parameters.leafExponent s K (e + 1))
  have hspos : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hF : 0 < F := by
    dsimp only [F]
    exact_mod_cast Parameters.leafDifferenceExponent_pos (s := s) (by omega) K e
  have hmargin : (A + 20) * ((2 ^ (s - 1) : ℕ) : ℝ) < F / (100 * s) :=
    leaf_weyl_loss_margin hs K e hm
  have hfrac : (F / (10 * s)) / 10 = F / (100 * s) := by ring
  have hnu : 20 * ((A + 20) / 20) = A + 20 := by ring
  have hstep : F / (100 * s) < F := by
    apply (div_lt_iff₀ (by positivity : 0 < 100 * (s : ℝ))).mpr
    have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
    nlinarith
  have h := TestGeometry.eventual_upper_weyl_error (rho := F / (10 * s))
    (nu := (A + 20) / 20) (C := F / 2) (K := 2 * F) s (by positivity)
    (by rw [hfrac, hnu]; exact hmargin)
    (by rw [hfrac, hnu]; linarith)
    (by rw [hnu]; linarith)
  have hC : 2 * (F / 2) = F := by ring
  simpa only [hfrac, hC, hnu, neg_mul, neg_div, F, A] using h

/-- Paper: b:sp-inherit. All tested Fourier frequencies and integer differencing multipliers fit the
original inherited range. -/
theorem eventual_leaf_multiplier_budget {s : ℕ} (hs : 2 ≤ s) (K e : ℕ) :
    ∀ᶠ Q : ℝ in atTop,
      (s.factorial : ℝ) * Q ^ 8 *
        (⌊Q ^ ((Parameters.leafDifferenceExponent s K e : ℝ) / (100 * s))⌋₊ : ℝ) ^ (s - 1) ≤
          Q ^ ((Parameters.leafDifferenceExponent s K e : ℝ) / 10) := by
  let F : ℝ := Parameters.leafDifferenceExponent s K e
  let h : ℝ := F / (100 * s)
  have hmargin : 8 + ((s - 1 : ℕ) : ℝ) * h < F / 10 := leaf_frequency_exponent_margin hs K e
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Parameters.eventually_const_mul_rpow_le (s.factorial : ℝ) hmargin] with Q hQ hbound
  have hQpos := zero_lt_one.trans_le hQ
  have hfloor : (⌊Q ^ h⌋₊ : ℝ) ≤ Q ^ h := Nat.floor_le (Real.rpow_nonneg hQpos.le _)
  have hprod := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hfloor (s - 1))
    (by positivity : 0 ≤ (s.factorial : ℝ) * Q ^ 8)
  have heq : (s.factorial : ℝ) * Q ^ 8 * (Q ^ h) ^ (s - 1) =
      (s.factorial : ℝ) * Q ^ (8 + ((s - 1 : ℕ) : ℝ) * h) := by
    rw [mul_assoc, Parameters.rpow_nat_power hQpos.le, ← Real.rpow_natCast Q 8,
      ← Real.rpow_add hQpos]
    congr 2
    ring
  rw [heq] at hprod
  exact hprod.trans hbound

/-- Paper: b:sp-upperdraw. Twenty powers of Fourier saving imply the claimed fourth-power arc
discrepancy at the exact eighth-power cutoff. -/
theorem leaf_arc_error {Q : ℕ} (hQ : 1 ≤ Q) :
    2 / Real.sqrt (Q ^ 8 : ℕ) + ((Q ^ 8 : ℕ) : ℝ) * (Q : ℝ) ^ (-(20 : ℝ)) ≤
      3 * (Q : ℝ) ^ (-(4 : ℝ)) := by
  have hQreal : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQpos : (0 : ℝ) < Q := zero_lt_one.trans_le hQreal
  have hsqrt : Real.sqrt (Q ^ 8 : ℕ) = (Q : ℝ) ^ 4 := by
    rw [Nat.cast_pow, show (Q : ℝ) ^ 8 = ((Q : ℝ) ^ 4) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hprod : ((Q ^ 8 : ℕ) : ℝ) * (Q : ℝ) ^ (-(20 : ℝ)) = (Q : ℝ) ^ (-(12 : ℝ)) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (Q : ℝ) 8, ← Real.rpow_add hQpos]
    norm_num
  rw [hsqrt, hprod]
  have hinv : 1 / (Q : ℝ) ^ 4 = (Q : ℝ) ^ (-(4 : ℝ)) := by
    rw [Real.rpow_neg hQpos.le]
    norm_num
  have hsmall := Real.rpow_le_rpow_of_exponent_le hQreal (by norm_num : -(12 : ℝ) ≤ -4)
  rw [show 2 / (Q : ℝ) ^ 4 = 2 * (1 / (Q : ℝ) ^ 4) by ring, hinv]
  linarith

end GelfondSarnak.Drawing
