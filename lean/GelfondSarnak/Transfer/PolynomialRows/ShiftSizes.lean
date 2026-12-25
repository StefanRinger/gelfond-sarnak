module

public import GelfondSarnak.Transfer.PolynomialRows.MovementFromModels

@[expose] public section

/-! The selected denominator and original draw range give the actual polynomial shift and prefactor
sizes. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters

/-- The exact paper parameters leave two full tolerance powers for the
original draw and ample room for every local auxiliary variable. -/
theorem weightK_shift_margin {degree B : ℕ} (hdegree : 1 ≤ degree) (hB : degree + 10 ≤ B) :
    100 * (weightC degree + 4) ≤ weightK degree B := by
  have hp := weight_parameters_pos hdegree hB
  have hB1 : 1 ≤ B := by omega
  have hBpow : 1 ≤ B ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hG : 100000 * weightC degree ≤ weightG degree B := by
    unfold weightG
    norm_num only [Nat.reducePow]
    nlinarith [Nat.mul_le_mul_right (100000 * weightC degree) hBpow]
  have hlength := (weight_length_margin hdegree hB).2
  have hmode : 12 * weightG degree B ≤ weightModePower degree B := by
    unfold weightModePower
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (12 * weightG degree B) (Nat.one_le_pow' degree 1)
  omega

/-- The concrete common smallness hypothesis supplies the local-shift exponent reserve. -/
theorem shift_scale_margin {degree B : ℕ} (hdegree : 1 ≤ degree) (hB : degree + 10 ≤ B)
    {tau zeta : ℝ} (hzeta : 0 < zeta)
    (hsmall : zeta ≤ tau / (1000 * B * weightF degree B)) :
    zeta * ((weightC degree : ℝ) + 4) ≤ tau / 100 := by
  have hp := weight_parameters_pos hdegree hB
  have hK : (0 : ℝ) < weightK degree B := by exact_mod_cast hp.2.2.2.2.2
  have hsmall' : zeta ≤ tau / (weightK degree B : ℝ) := by simpa [weightK] using hsmall
  have hbudget := (le_div_iff₀ hK).mp hsmall'
  have hmargin : 100 * ((weightC degree : ℝ) + 4) ≤ weightK degree B := by exact_mod_cast weightK_shift_margin hdegree hB
  have hh := mul_le_mul_of_nonneg_left hmargin hzeta.le
  nlinarith

/-- Paper: b:sp-avoid, b:sp-move.
The actual uniform draw `u≤Y^(2τ)`, original denominator, and local
auxiliary ranges give the required signed shift and every integer
constraint prefactor size. -/
theorem eventually_polynomial_shift_sizes (degree B : ℕ)
    (hdegree : 1 ≤ degree) (hB : degree + 10 ≤ B)
    {tau zeta : ℝ} (htau : 0 < tau) (hzeta : 0 < zeta)
    (hsmall : zeta ≤ tau / (1000 * B * weightF degree B)) :
    ∀ᶠ Y : ℝ in atTop, ∀ (denominator D M u : ℕ),
      1 ≤ denominator → 1 ≤ D → 1 ≤ u →
      (denominator : ℝ) ≤ (Y ^ zeta) ^ (rowOmega degree ^ 4) →
      (D : ℝ) ≤ (Y ^ zeta) ^ ((weightC degree : ℝ) + 1) →
      (u : ℝ) ≤ Y ^ (2 * tau) →
      ∀ x t : ℤ, |(x : ℝ)| ≤ (Y ^ zeta) ^ 2 → |(t : ℝ)| ≤ (Y ^ zeta) ^ 2 →
        let b := constraintDenominator degree denominator
        let d := b * D * u
        (d : ℝ) ≤ Y ^ (3 * tau) ∧
        |((x + (d : ℤ) * t : ℤ) : ℝ)| ≤ Y ^ (3 * tau) ∧
        ∀ k : ℕ, k ≤ degree → (constraintPrefactor (b * u) d M k : ℝ) ≤ Y ^ (3 * degree * tau) := by
  have hmargin := shift_scale_margin hdegree hB hzeta hsmall
  have hC : (0 : ℝ) ≤ weightC degree := Nat.cast_nonneg _
  have htwo : 2 * zeta ≤ tau / 100 := by nlinarith
  have hexp : (201 / 100 : ℝ) * tau < 3 * tau := by linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_const_mul_rpow_le 2 hexp] with Y hY hbudget
  intro denominator D M u hdenominator hD hu hdenominatorHeight hDHeight huHeight x t hx ht
  let b := constraintDenominator degree denominator
  let d := b * D * u
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hN : 1 ≤ Y ^ zeta := Real.one_le_rpow hY hzeta.le
  have hb : (b : ℝ) ≤ Y ^ zeta := constraintDenominator_le_scale hdegree hN hdenominatorHeight
  have hbPos : 1 ≤ b := Nat.one_le_pow _ _ (by omega)
  have hdPos : 1 ≤ d := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hlinear : b * u ≤ d := by
    dsimp only [d]
    simpa only [Nat.mul_one] using Nat.mul_le_mul_right u (Nat.mul_le_mul_left b hD)
  have hNtwo : (Y ^ zeta) ^ (2 : ℕ) = Y ^ (2 * zeta) := by
    rw [rpow_nat_power hYpos.le]
    congr 1
    norm_num
    ring
  have hdBound : (d : ℝ) ≤ Y ^ (zeta * ((weightC degree : ℝ) + 2) + 2 * tau) := by
    calc
      _ = (b : ℝ) * D * u := by simp only [d, Nat.cast_mul]
      _ ≤ Y ^ zeta * (Y ^ zeta) ^ ((weightC degree : ℝ) + 1) * Y ^ (2 * tau) :=
        mul_le_mul (mul_le_mul hb hDHeight (Nat.cast_nonneg _) (Real.rpow_nonneg hYpos.le _)) huHeight
          (Nat.cast_nonneg _) (by positivity)
      _ = _ := by
        rw [← Real.rpow_mul hYpos.le, ← Real.rpow_add hYpos, ← Real.rpow_add hYpos]
        congr 1
        ring
  have hdFinal : (d : ℝ) ≤ Y ^ (3 * tau) := hdBound.trans
    (Real.rpow_le_rpow_of_exponent_le hY (by nlinarith))
  have hxFinal : |(x : ℝ)| ≤ Y ^ ((201 / 100 : ℝ) * tau) := by
    rw [hNtwo] at hx
    exact hx.trans (Real.rpow_le_rpow_of_exponent_le hY (by linarith))
  have hdtFinal : (d : ℝ) * |(t : ℝ)| ≤ Y ^ ((201 / 100 : ℝ) * tau) := by
    calc
      _ ≤ Y ^ (zeta * ((weightC degree : ℝ) + 2) + 2 * tau) * (Y ^ zeta) ^ 2 :=
        mul_le_mul hdBound ht (abs_nonneg _) (Real.rpow_nonneg hYpos.le _)
      _ = Y ^ (zeta * ((weightC degree : ℝ) + 4) + 2 * tau) := by
        rw [hNtwo, ← Real.rpow_add hYpos]
        congr 1
        ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hY (by linarith)
  refine ⟨hdFinal, ?_, ?_⟩
  · simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    calc
      _ ≤ |(x : ℝ)| + |(d : ℝ) * t| := abs_add_le _ _
      _ = |(x : ℝ)| + (d : ℝ) * |(t : ℝ)| := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
      _ ≤ 2 * Y ^ ((201 / 100 : ℝ) * tau) := by linarith
      _ ≤ _ := hbudget
  · intro k hk
    have hp : (constraintPrefactor (b * u) d M k : ℝ) ≤ (d : ℝ) ^ degree := by
      exact_mod_cast constraintPrefactor_le_power hlinear hdPos hdegree hk
    apply hp.trans
    calc
      _ ≤ (Y ^ (3 * tau)) ^ degree := pow_le_pow_left₀ (Nat.cast_nonneg _) hdFinal _
      _ = _ := by rw [rpow_nat_power hYpos.le]; congr 1; ring

end
end GelfondSarnak.Transfer.PolynomialRows
