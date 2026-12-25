import GelfondSarnak.Power.SingleFinite
import GelfondSarnak.Parameters.PowerBudgets

/-! # Fixed quantitative choices for the single power exponential estimate -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PowerTransfer

/-- Paper: b:power-phase-single. The number of differences is fixed by the exponent alone. -/
def singleDifferenceCount (c : ℝ) : ℕ := ⌈c⌉₊

/-- Paper: b:power-phase-single. The draw scale balances the final first derivative at exponent
`-1/2`. -/
def singleStepExponent (c : ℝ) : ℝ :=
  ((singleDifferenceCount c : ℝ) + 1 / 2 - c) / singleDifferenceCount c

/-- Paper: b:power-phase-single. The small-step loss is fixed before the amplitude and interval. -/
def singleSmallExponent (c : ℝ) : ℝ := 1 / (100 * singleDifferenceCount c)

/-- Paper: b:power-phase-single. A concrete positive saving exponent. -/
def singleSaving (c : ℝ) : ℝ := singleSmallExponent c / (8 * ((2 ^ singleDifferenceCount c : ℕ) : ℝ))

/-- Paper: b:power-phase-single. The derivative order and the power itself satisfy exact
adjacent-integer bounds. -/
theorem singleDifferenceCount_bounds {c : ℝ} (hc : 1 < c) :
    2 ≤ singleDifferenceCount c ∧ c ≤ (singleDifferenceCount c : ℝ) ∧
      (singleDifferenceCount c : ℝ) < c + 1 := by
  have hlo : c ≤ (⌈c⌉₊ : ℝ) := Nat.le_ceil c
  have hhi : (⌈c⌉₊ : ℝ) < c + 1 := Nat.ceil_lt_add_one (by linarith)
  have hn : (1 : ℝ) < (⌈c⌉₊ : ℝ) := hc.trans_le hlo
  have hn' : 1 < ⌈c⌉₊ := by exact_mod_cast hn
  exact ⟨by dsimp only [singleDifferenceCount]; omega, hlo, hhi⟩

/-- Paper: b:power-phase-single. The draw exponent lies between `1/(2n)` and `3/4`. -/
theorem singleStepExponent_bounds {c : ℝ} (hc : 1 < c) :
    1 / (2 * singleDifferenceCount c) ≤ singleStepExponent c ∧ singleStepExponent c < 3 / 4 := by
  obtain ⟨hn, hlo, hhi⟩ := singleDifferenceCount_bounds hc
  have hn2 : (2 : ℝ) ≤ singleDifferenceCount c := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < singleDifferenceCount c := by linarith
  unfold singleStepExponent
  constructor
  · apply (le_div_iff₀ hnpos).mpr
    have he : (1 / (2 * (singleDifferenceCount c : ℝ))) * singleDifferenceCount c = 1 / 2 := by
      field_simp
    rw [he]
    linarith
  · apply (div_lt_iff₀ hnpos).mpr
    nlinarith

/-- Paper: b:power-phase-single. The draw and small-step exponents have their exact algebraic
effects on the derivative power. -/
theorem single_exponent_identities {c : ℝ} (hc : 1 < c) :
    singleStepExponent c * (singleDifferenceCount c : ℝ) + c - (singleDifferenceCount c + 1 : ℕ) = -(1 / 2 : ℝ) ∧
      singleSmallExponent c * (singleDifferenceCount c : ℝ) = 1 / 100 ∧
      singleSaving c * ((2 ^ singleDifferenceCount c : ℕ) : ℝ) = singleSmallExponent c / 8 := by
  have hn : (0 : ℝ) < singleDifferenceCount c := by
    have hh := (singleDifferenceCount_bounds hc).1
    exact_mod_cast (show 0 < singleDifferenceCount c by omega)
  have hpow : (((2 ^ singleDifferenceCount c : ℕ) : ℝ)) ≠ 0 := by positivity
  constructor
  · unfold singleStepExponent
    rw [div_mul_cancel₀ _ hn.ne']
    push_cast
    ring
  constructor
  · unfold singleSmallExponent
    field_simp
  · unfold singleSaving
    field_simp

/-- Paper: b:power-phase-single. All four eventual error powers have strict margins before any
amplitude or interval is chosen. -/
theorem single_exponent_margins {c : ℝ} (hc : 1 < c) :
    0 < singleStepExponent c ∧ 0 < singleSmallExponent c ∧ 0 < singleSaving c ∧
      singleSaving c < 1 ∧ singleSmallExponent c < singleStepExponent c ∧
      singleSaving c * ((2 ^ singleDifferenceCount c : ℕ) : ℝ) < singleSmallExponent c ∧
      singleSaving c * ((2 ^ singleDifferenceCount c : ℕ) : ℝ) < singleStepExponent c ∧
      singleStepExponent c + singleSaving c +
        singleSaving c * ((2 ^ singleDifferenceCount c : ℕ) : ℝ) < 1 ∧
      singleSaving c + singleSaving c * ((2 ^ singleDifferenceCount c : ℕ) : ℝ) < 29 / 100 := by
  obtain ⟨hn, hclow, hchi⟩ := singleDifferenceCount_bounds hc
  have hn2 : (2 : ℝ) ≤ singleDifferenceCount c := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < singleDifferenceCount c := by linarith
  have heps : 0 < singleSmallExponent c := by unfold singleSmallExponent; positivity
  have hdelta : 0 < singleSaving c := by unfold singleSaving; positivity
  obtain ⟨hstepLower, hstepUpper⟩ := singleStepExponent_bounds hc
  have heq := single_exponent_identities hc
  have hepsup : singleSmallExponent c ≤ 1 / 200 := by
    unfold singleSmallExponent
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith
  have hepsstep : singleSmallExponent c < singleStepExponent c := by
    have hscale : 50 * singleSmallExponent c = 1 / (2 * singleDifferenceCount c) := by
      unfold singleSmallExponent
      ring
    rw [← hscale] at hstepLower
    linarith
  have hpow : (1 : ℝ) ≤ ((2 ^ singleDifferenceCount c : ℕ) : ℝ) := by
    exact_mod_cast (one_le_pow₀ (by norm_num : (1 : ℕ) ≤ 2) (n := singleDifferenceCount c))
  have hdeltaUp : singleSaving c ≤ singleSmallExponent c / 8 := by
    nlinarith [heq.2.2]
  refine ⟨heps.trans hepsstep, heps, hdelta, ?_, hepsstep, ?_, ?_, ?_, ?_⟩ <;>
    nlinarith [heq.2.2]

end GelfondSarnak.PowerTransfer
