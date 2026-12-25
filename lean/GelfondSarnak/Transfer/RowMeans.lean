module

public import GelfondSarnak.Transfer.RowCancellation

@[expose] public section

/-! Means of the actual independent-row product of tents, with original row tests. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer
noncomputable section
open Classical

/-- The actual circle coordinate at an integer argument; no coefficient,
target, or order is discarded. -/
def RowCoordinates.coordinate {ι κ : Type*} (data : RowCoordinates ι κ)
    (value : κ → ℝ) (target : ι → ℝ) (u : ℤ) (i : ι) : UnitAddCircle :=
  (((data.multiplier i : ℝ) * value (data.row i) * (u : ℝ) ^ data.order i - target i : ℝ) : UnitAddCircle)

/-- The actual normalized product of tents on all original coordinates. -/
def RowCoordinates.weight {ι κ : Type*} [Fintype ι] (data : RowCoordinates ι κ)
    (radius : ι → ℝ) (value : κ → ℝ) (target : ι → ℝ) (u : ℤ) : ℝ :=
  productTentWeight radius (data.coordinate value target u)

/-- Paper: b:sp-adm.
The true weight has mean one up to the exact Fourier-mass and tail losses,
from only the original row separation tests and numerical Weyl budgets.
The starting integer and all targets are uniform. -/
theorem RowCoordinates.weight_mean_one {ι κ : Type*} [Fintype ι] [Fintype κ]
    (data : RowCoordinates ι κ) (value : κ → ℝ) (target : ι → ℝ)
    (radius : ι → ℝ) (hr : ∀ i, 0 < radius i) (hrhalf : ∀ i, radius i ≤ 1 / 2)
    {r B L H : ℕ} (hB : 0 < B) (hL : 0 < L) (hH : 1 ≤ H) (A : ℤ)
    (horder : ∀ i, data.order i ≤ r)
    {C F gap error : ℝ} (hC : 0 ≤ C) (hgap : 0 < gap)
    (hmultiplier : ∀ i, (data.multiplier i : ℝ) ≤ C)
    (tests : RowNonresonance value F gap)
    (budget : RowFourierBudget r B L H C F gap error)
    (linear_error : 1 / (2 * L * gap) ≤ error) :
    ‖intervalMean A L (fun u => (data.weight radius value target u : ℂ)) - 1‖ ≤
      inverseRadiusProduct radius * error +
        inverseRadiusProduct radius * ∑ i, 2 / (radius i * H) := by
  letI : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  have hmean := productTent_mean_one (FiniteLaw.uniform (Fin L)) radius hr hrhalf H hH
    (fun u => data.coordinate value target (A + u.val)) budget.error_nonneg (fun k hk hk0 => ?_)
  · rw [intervalMean_eq_uniform A hL]
    change ‖(FiniteLaw.uniform (Fin L)).complex
      (fun u => (productTentWeight radius (data.coordinate value target (A + u.val)) : ℂ)) - 1‖ ≤ _
    rw [complex_of_real, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hmean
  · have he (u : ℤ) : productCirclePhase k (data.coordinate value target u) =
        e ((data.phasePolynomial k value target 0).eval (u : ℝ)) := by
      unfold RowCoordinates.coordinate
      simpa only [zero_mul, e_zero, mul_one] using
        data.productCirclePhase_eq k value target 0 (u : ℝ)
    simp_rw [he]
    rw [← intervalMean_eq_uniform A hL (fun n => e ((data.phasePolynomial k value target 0).eval (n : ℝ)))]
    exact data.phasePolynomial_cancel k hk0 value target hB hL A horder
      (Nat.cast_nonneg _) hC hgap
      (fun i => by exact_mod_cast (mem_frequencyBox H k).mp hk i)
      hmultiplier tests budget linear_error

/-- Paper: b:sp-lin, b:sp-avoid.
The actual normalized row weight cancels against the original linear twist.
The zero weight frequency is controlled by the original avoidance test,
while every higher occupied degree is controlled by the original row tests. -/
theorem RowCoordinates.weight_twisted_mean {ι κ : Type*} [Fintype ι] [Fintype κ]
    (data : RowCoordinates ι κ) (value : κ → ℝ) (target : ι → ℝ)
    (radius : ι → ℝ) (hr : ∀ i, 0 < radius i) (hrhalf : ∀ i, radius i ≤ 1 / 2)
    (linearMultiplier : κ → ℕ)
    (hlinear : ∀ i, data.order i = 1 → data.multiplier i = linearMultiplier (data.row i))
    (twist : ℝ) {r B L H : ℕ} (hB : 0 < B) (hL : 0 < L) (hH : 1 ≤ H) (A : ℤ)
    (horder : ∀ i, data.order i ≤ r)
    {C F gap linearGap error : ℝ} (hC : 0 ≤ C) (hgap : 0 < gap) (hlinearGap : 0 < linearGap)
    (hmultiplier : ∀ i, (data.multiplier i : ℝ) ≤ C)
    (tests : RowNonresonance value F gap)
    (avoid : LinearRowAvoidance value linearMultiplier H twist linearGap)
    (budget : RowFourierBudget r B L H C F gap error)
    (linear_error : 1 / (2 * L * linearGap) ≤ error) :
    ‖intervalMean A L (fun u => (data.weight radius value target u : ℂ) * e (twist * u))‖ ≤
      inverseRadiusProduct radius * error +
        inverseRadiusProduct radius * ∑ i, 2 / (radius i * H) := by
  letI : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  have hmean := productTent_twisted_mean (FiniteLaw.uniform (Fin L)) radius hr hrhalf H hH
    (fun u => data.coordinate value target (A + u.val)) (fun u => e (twist * (A + u.val : ℤ)))
    (fun _ => norm_e _) budget.error_nonneg (fun k hk => ?_)
  · simpa only [intervalMean_eq_uniform A hL, RowCoordinates.weight] using hmean
  · have he (u : ℤ) : productCirclePhase k (data.coordinate value target u) * e (twist * u) =
        e ((data.phasePolynomial k value target twist).eval (u : ℝ)) :=
      data.productCirclePhase_eq k value target twist (u : ℝ)
    simp_rw [he]
    rw [← intervalMean_eq_uniform A hL (fun n => e ((data.phasePolynomial k value target twist).eval (n : ℝ)))]
    exact data.phasePolynomial_twisted_cancel k value target linearMultiplier hlinear twist hB hL A horder
      (Nat.cast_nonneg _) hC hgap hlinearGap
      (fun i => by exact_mod_cast (mem_frequencyBox H k).mp hk i)
      hmultiplier tests avoid budget linear_error

end
end GelfondSarnak.Transfer
