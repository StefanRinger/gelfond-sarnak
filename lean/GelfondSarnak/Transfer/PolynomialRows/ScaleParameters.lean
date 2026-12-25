module

public import GelfondSarnak.Transfer.PolynomialRows.FinalBudgets

@[expose] public section

/-! The exact polynomial-row scale sequence from the paper, including its backward recursion. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters

/-- Paper: b:sp-rows. The fixed geometric slack. -/
def rowOmega (degree : ℕ) : ℝ := ((10 : ℝ) ^ 8 * degree ^ 2 * 4 ^ degree)⁻¹

/-- Paper: b:sp-rows. The tolerance exponent at the original stage. -/
def rowTau (degree stage : ℕ) : ℝ := ((100 * (degree : ℝ)) ^ (stage + 1))⁻¹

/-- Paper: b:sp-rows. The exact backward local-scale ratio. -/
def rowScaleRatio (degree B : ℕ) : ℝ :=
  rowOmega degree ^ 5 / (100 * rowHeightExponent degree B)

/-- Paper: b:sp-rows. A terminal choice determines every earlier local scale. -/
def rowZeta (degree B stages : ℕ) (terminal : ℝ) (stage : ℕ) : ℝ :=
  rowScaleRatio degree B ^ (stages - stage) * terminal

/-- The slack is positive and at most one. -/
theorem rowOmega_bounds {degree : ℕ} (hdegree : 1 ≤ degree) :
    0 < rowOmega degree ∧ rowOmega degree ≤ 1 := by
  have hd : (1 : ℝ) ≤ degree := by exact_mod_cast hdegree
  have hpow : (1 : ℝ) ≤ 4 ^ degree := one_le_pow₀ (by norm_num)
  have hden : 1 ≤ (10 : ℝ) ^ 8 * degree ^ 2 * 4 ^ degree := by
    have hs : (1 : ℝ) ≤ degree ^ 2 := one_le_pow₀ hd
    nlinarith
  unfold rowOmega
  refine ⟨by positivity, ?_⟩
  simpa only [one_div, inv_one] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hden

/-- Every original tolerance is positive. -/
theorem rowTau_pos {degree : ℕ} (hdegree : 1 ≤ degree) (stage : ℕ) : 0 < rowTau degree stage := by
  have hd : (0 : ℝ) < degree := by exact_mod_cast hdegree
  unfold rowTau
  positivity

/-- Tolerances have precisely the prescribed successive factor. -/
theorem rowTau_step {degree : ℕ} (hdegree : 1 ≤ degree) (stage : ℕ) :
    rowTau degree stage = (100 * (degree : ℝ)) * rowTau degree (stage + 1) := by
  have hd : (0 : ℝ) < degree := by exact_mod_cast hdegree
  unfold rowTau
  rw [pow_succ]
  field_simp
  simp only [pow_succ]
  ring

/-- Tolerance exponents decrease with the original stage. -/
theorem rowTau_antitone {degree : ℕ} (hdegree : 1 ≤ degree) : Antitone (rowTau degree) := by
  have hd : (1 : ℝ) ≤ degree := by exact_mod_cast hdegree
  exact row_tau_antitone _ (by linarith : (1 : ℝ) ≤ 100 * degree)
    (fun t => (rowTau_pos hdegree t).le) (rowTau_step hdegree)

/-- The first tolerance gives the upper bound at every stage. -/
theorem rowTau_le_first {degree : ℕ} (hdegree : 1 ≤ degree) (stage : ℕ) :
    rowTau degree stage ≤ 1 / (100 * (degree : ℝ)) := by
  have hh := rowTau_antitone hdegree (Nat.zero_le stage)
  simpa only [rowTau, zero_add, pow_one, one_div] using hh

/-- Every original tolerance is at most one. -/
theorem rowTau_le_one {degree : ℕ} (hdegree : 1 ≤ degree) (stage : ℕ) : rowTau degree stage ≤ 1 := by
  have hd : (1 : ℝ) ≤ degree := by exact_mod_cast hdegree
  apply (rowTau_le_first hdegree stage).trans
  apply (div_le_one (by positivity : 0 < 100 * (degree : ℝ))).mpr
  linarith

/-- The one-step height exponent is a positive integer, independently of the row list. -/
theorem rowHeightExponent_one (degree B : ℕ) : 1 ≤ rowHeightExponent degree B := by
  unfold rowHeightExponent
  omega

/-- The backward scale ratio is positive and at most one half. -/
theorem rowScaleRatio_bounds {degree : ℕ} (hdegree : 1 ≤ degree) (B : ℕ) :
    0 < rowScaleRatio degree B ∧ rowScaleRatio degree B ≤ 1 / 2 := by
  obtain ⟨ho, hoOne⟩ := rowOmega_bounds hdegree
  have hK : (1 : ℝ) ≤ rowHeightExponent degree B := by exact_mod_cast rowHeightExponent_one degree B
  have hpow : rowOmega degree ^ 5 ≤ 1 := pow_le_one₀ ho.le hoOne
  unfold rowScaleRatio
  refine ⟨by positivity, ?_⟩
  apply (div_le_iff₀ (by positivity : 0 < 100 * (rowHeightExponent degree B : ℝ))).mpr
  nlinarith

/-- Every original local scale exponent is positive. -/
theorem rowZeta_pos {degree : ℕ} (hdegree : 1 ≤ degree) (B stages : ℕ)
    {terminal : ℝ} (hterminal : 0 < terminal) (stage : ℕ) :
    0 < rowZeta degree B stages terminal stage := by
  unfold rowZeta
  exact mul_pos (pow_pos (rowScaleRatio_bounds hdegree B).1 _) hterminal

/-- The closed formula implements the exact backward recursion. -/
theorem rowZeta_step (degree B stages : ℕ) (terminal : ℝ) {stage : ℕ} (hstage : stage < stages) :
    rowZeta degree B stages terminal stage =
      (rowOmega degree ^ 5 / (100 * rowHeightExponent degree B)) *
        rowZeta degree B stages terminal (stage + 1) := by
  unfold rowZeta
  have he : stages - stage = stages - (stage + 1) + 1 := by omega
  rw [he, pow_succ]
  unfold rowScaleRatio
  ring

/-- Earlier scale exponents never exceed the terminal choice. -/
theorem rowZeta_le_terminal {degree : ℕ} (hdegree : 1 ≤ degree) (B stages stage : ℕ)
    {terminal : ℝ} (hterminal : 0 ≤ terminal) : rowZeta degree B stages terminal stage ≤ terminal := by
  obtain ⟨hr, hrHalf⟩ := rowScaleRatio_bounds hdegree B
  have hp := pow_le_one₀ hr.le (show rowScaleRatio degree B ≤ 1 by linarith) (n := stages - stage)
  exact (mul_le_mul_of_nonneg_right hp hterminal).trans_eq (one_mul terminal)

/-- The paper's terminal choice supplies its quantitative smallness at
every possible earlier original stage. -/
theorem rowZeta_small {degree B stages stage : ℕ} (hdegree : 1 ≤ degree) (hB : 1 ≤ B)
    {terminal : ℝ} (hterminal : 0 ≤ terminal)
    (hterminalBound : terminal ≤ rowTau degree stages / (10000 * B * rowHeightExponent degree B))
    (hstage : stage ≤ stages) :
    rowZeta degree B stages terminal stage ≤ rowTau degree stage / (10000 * B * rowHeightExponent degree B) := by
  have hK : (1 : ℝ) ≤ rowHeightExponent degree B := by exact_mod_cast rowHeightExponent_one degree B
  have hBR : (1 : ℝ) ≤ B := by exact_mod_cast hB
  exact (rowZeta_le_terminal hdegree B stages stage hterminal).trans
    (hterminalBound.trans (div_le_div_of_nonneg_right (rowTau_antitone hdegree hstage) (by positivity)))

/-- The exact terminal constraint supplies the inverse multiplier margin. -/
theorem rowZeta_inverse_margin {degree B stages stage : ℕ} (hdegree : 1 ≤ degree) (hB : 1 ≤ B)
    {terminal : ℝ} (hterminal : 0 < terminal)
    (hterminalBound : terminal ≤ rowTau degree stages / (10000 * B * rowHeightExponent degree B))
    (hstage : stage ≤ stages) :
    rowZeta degree B stages terminal stage * rowDensityExponent degree B * inverseExponent degree ≤
      rowTau degree stage / 100 := by
  have hK : (1 : ℝ) ≤ rowHeightExponent degree B := by exact_mod_cast rowHeightExponent_one degree B
  have hBR : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hz := rowZeta_pos hdegree B stages hterminal stage
  have hsmall := rowZeta_small hdegree hB hterminal.le hterminalBound hstage
  have hbudget := (le_div_iff₀ (by positivity : (0 : ℝ) < 10000 * B * rowHeightExponent degree B)).mp hsmall
  have hmargin : (rowDensityExponent degree B : ℝ) * inverseExponent degree ≤ rowHeightExponent degree B := by
    exact_mod_cast (show rowDensityExponent degree B * inverseExponent degree ≤ rowHeightExponent degree B by
      have hh := rowHeightExponent_margin degree B; omega)
  have hfirst := mul_le_mul_of_nonneg_left hmargin hz.le
  have hmul : 100 * (rowZeta degree B stages terminal stage * rowHeightExponent degree B) ≤
      rowZeta degree B stages terminal stage * (10000 * B * rowHeightExponent degree B) := by
    nlinarith [mul_nonneg hz.le (by positivity : (0 : ℝ) ≤ rowHeightExponent degree B)]
  nlinarith

/-- The same terminal constraint also makes the local scale exponent
smaller than its tolerance exponent. -/
theorem rowZeta_le_tau {degree B stages stage : ℕ} (hdegree : 1 ≤ degree) (hB : 1 ≤ B)
    {terminal : ℝ} (hterminal : 0 < terminal)
    (hterminalBound : terminal ≤ rowTau degree stages / (10000 * B * rowHeightExponent degree B))
    (hstage : stage ≤ stages) : rowZeta degree B stages terminal stage ≤ rowTau degree stage := by
  have hK : (1 : ℝ) ≤ rowHeightExponent degree B := by exact_mod_cast rowHeightExponent_one degree B
  have hBR : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hden : (1 : ℝ) ≤ 10000 * B * rowHeightExponent degree B := by nlinarith
  apply (rowZeta_small hdegree hB hterminal.le hterminalBound hstage).trans
  exact div_le_self (rowTau_pos hdegree stage).le hden

end
end GelfondSarnak.Transfer.PolynomialRows
