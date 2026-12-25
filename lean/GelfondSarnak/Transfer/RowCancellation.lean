module

public import GelfondSarnak.Transfer.RowLinear

@[expose] public section

/-! Simultaneous cancellation of all actual row modes from elementary numerical budgets. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer
noncomputable section
open Classical

/-- The arithmetic budgets for applying the proved Weyl estimate at every
possible occupied order. These are inequalities between real numbers only;
no character-sum or weight estimate is included in this structure. -/
structure RowFourierBudget (r B L : ℕ) (H C F gap error : ℝ) : Prop where
  error_nonneg : 0 ≤ error
  linear_coeff : H * C ≤ F
  higher_coeff : ∀ degree : ℕ, 2 ≤ degree → degree ≤ r →
    (degree.factorial : ℝ) * (B : ℝ) ^ (degree - 1) * (H * C) ≤ F
  higher_error : ∀ degree : ℕ, 2 ≤ degree → degree ≤ r →
    (degree - 1 : ℕ) / (B : ℝ) + vdError (degree - 1) B L +
      1 / (2 * L * gap) ≤ error ^ (2 ^ (degree - 1))

/-- Paper: b:sp-adm.
Every nonzero original frequency has a highest occupied order. The exact
linear and Weyl estimates therefore give the uniform error from original row separation and purely
numerical budgets. -/
theorem RowCoordinates.phasePolynomial_cancel {ι κ : Type*} [Fintype ι] [Fintype κ]
    (data : RowCoordinates ι κ) (frequency : ι → ℤ) (hfrequency_ne : frequency ≠ 0)
    (value : κ → ℝ) (target : ι → ℝ)
    {r B L : ℕ} (hB : 0 < B) (hL : 0 < L) (A : ℤ)
    (horder : ∀ i, data.order i ≤ r)
    {H C F gap error : ℝ} (hH : 0 ≤ H) (hC : 0 ≤ C) (hgap : 0 < gap)
    (hfrequency : ∀ i, |(frequency i : ℝ)| ≤ H)
    (hmultiplier : ∀ i, (data.multiplier i : ℝ) ≤ C)
    (tests : RowNonresonance value F gap)
    (budget : RowFourierBudget r B L H C F gap error)
    (linear_error : 1 / (2 * L * gap) ≤ error) :
    ‖intervalMean A L (fun n => e ((data.phasePolynomial frequency value target 0).eval (n : ℝ)))‖ ≤ error := by
  obtain ⟨i, hi, hmax⟩ := data.exists_highest_order frequency hfrequency_ne
  have hrow := data.rowCombination_ne_zero frequency i hi
  have hpos := data.order_pos i
  by_cases hlinear : data.order i = 1
  · have hbound := data.phasePolynomial_linear frequency value target hL A
      (fun j hj => by simpa only [hlinear] using hmax j hj)
      (by simpa only [hlinear] using hrow) hH hC hgap hfrequency hmultiplier
      (tests.mono budget.linear_coeff)
    exact hbound.trans linear_error
  · have hdegree : 2 ≤ data.order i := by omega
    have hbound := data.phasePolynomial_weyl frequency value target 0 hdegree hB hL A hmax hrow
      hH hC hgap hfrequency hmultiplier (tests.mono (budget.higher_coeff _ hdegree (horder i)))
    exact le_of_pow_le_pow_left₀ (by positivity : 2 ^ (data.order i - 1) ≠ 0) budget.error_nonneg
      (hbound.trans (budget.higher_error _ hdegree (horder i)))

/-- Paper: b:sp-lin, b:sp-avoid.
The twisted estimate includes the zero Fourier vector. Genuine higher modes
use the original row tests, and all linear modes use the original avoidance
condition before any row multiplier is absorbed. -/
theorem RowCoordinates.phasePolynomial_twisted_cancel {ι κ : Type*} [Fintype ι] [Fintype κ]
    (data : RowCoordinates ι κ) (frequency : ι → ℤ)
    (value : κ → ℝ) (target : ι → ℝ) (linearMultiplier : κ → ℕ)
    (hlinear : ∀ i, data.order i = 1 → data.multiplier i = linearMultiplier (data.row i))
    (twist : ℝ) {r B L : ℕ} (hB : 0 < B) (hL : 0 < L) (A : ℤ)
    (horder : ∀ i, data.order i ≤ r)
    {H C F gap linearGap error : ℝ} (hH : 0 ≤ H) (hC : 0 ≤ C)
    (hgap : 0 < gap) (hlinearGap : 0 < linearGap)
    (hfrequency : ∀ i, |(frequency i : ℝ)| ≤ H)
    (hmultiplier : ∀ i, (data.multiplier i : ℝ) ≤ C)
    (tests : RowNonresonance value F gap)
    (avoid : LinearRowAvoidance value linearMultiplier H twist linearGap)
    (budget : RowFourierBudget r B L H C F gap error)
    (linear_error : 1 / (2 * L * linearGap) ≤ error) :
    ‖intervalMean A L (fun n => e ((data.phasePolynomial frequency value target twist).eval (n : ℝ)))‖ ≤ error := by
  by_cases hactive : ∀ i, frequency i ≠ 0 → data.order i ≤ 1
  · exact (data.phasePolynomial_twisted_linear frequency value target linearMultiplier hlinear
      twist hL A hactive hH hlinearGap hfrequency avoid).trans linear_error
  · have hf : frequency ≠ 0 := by
      intro hf
      apply hactive
      simp [hf]
    obtain ⟨i, hi, hmax⟩ := data.exists_highest_order frequency hf
    have hdegree : 2 ≤ data.order i := by
      by_contra hn
      apply hactive
      intro j hj
      have := hmax j hj
      omega
    have hbound := data.phasePolynomial_weyl frequency value target twist hdegree hB hL A hmax
      (data.rowCombination_ne_zero frequency i hi) hH hC hgap hfrequency hmultiplier
      (tests.mono (budget.higher_coeff _ hdegree (horder i)))
    exact le_of_pow_le_pow_left₀ (by positivity : 2 ^ (data.order i - 1) ≠ 0) budget.error_nonneg
      (hbound.trans (budget.higher_error _ hdegree (horder i)))

end
end GelfondSarnak.Transfer
