module

public import GelfondSarnak.Transfer.PolynomialRows.Slopes.WeightedTests

@[expose] public section

/-! Return from the common normalized constraint law to the paper's
literal positive outer data masses, without conditioning on good draws. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Drawing

/-- A genuine original mean within one half of one is at most two. -/
theorem intervalWeight_mean_upper (A : ℤ) (L : ℕ) (weight : ℤ → ℝ)
    (hmean : ‖intervalMean A L (fun u => (weight u : ℂ)) - 1‖ ≤ 1 / 2) :
    weightMean (intervalWeight A L weight) ≤ 2 := by
  rw [← intervalWeight_mean, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at hmean
  have h := (abs_le.mp hmean).2
  linarith

/-- Paper: b:sp-avoid, b:sp-pol. Multiplying the genuine
normalized law by the actual original mean restores every original atom. -/
theorem original_weight_atom_identity {U : ℕ} (hU : 0 < U) (w : Fin U → ℝ)
    (hsum : 0 < ∑ i, w i) (law : FiniteLaw (Fin U))
    (hlaw : ∀ i, law.weight i = w i / ∑ j, w j) (i : Fin U) :
    w i / (U : ℝ) = weightMean w * law.weight i := by
  rw [hlaw, weightMean]
  have hUr : (U : ℝ) ≠ 0 := by exact_mod_cast hU.ne'
  field_simp [hsum.ne', hUr]

/-- Paper: b:sp-marg, b:sp-mix, b:sp-pol. The original weighted event
mass is exactly its probability under the same normalized law times the
unchanged mean of the original weight. No successful-event normalization occurs. -/
theorem original_weighted_event_identity {U : ℕ} {ι : Type*} [Fintype ι]
    (hU : 0 < U) (w : Fin U → ℝ) (hsum : 0 < ∑ i, w i)
    (law : FiniteLaw (Fin U)) (hlaw : ∀ i, law.weight i = w i / ∑ j, w j)
    (inner : FiniteLaw ι) (event : Fin U × ι → Prop) :
    (∑ i, w i * inner.real (fun x => if event (i, x) then 1 else 0)) / (U : ℝ) =
      weightMean w * (law.prod inner).real (fun p => if event p then 1 else 0) := by
  rw [FiniteLaw.prod_real, FiniteLaw.real]
  rw [Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc, ← original_weight_atom_identity hU w hsum law hlaw i]
  ring

/-- Paper: b:sp-marg, b:sp-mix, b:sp-pol. A genuine probability failure
bound loses at most the factor two from the original mean when restored
to the original unnormalized polynomial-transfer data mass. -/
theorem original_weighted_event_bound {U : ℕ} {ι : Type*} [Fintype ι]
    (hU : 0 < U) (w : Fin U → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : 0 < ∑ i, w i) (hmean : weightMean w ≤ 2)
    (law : FiniteLaw (Fin U)) (hlaw : ∀ i, law.weight i = w i / ∑ j, w j)
    (inner : FiniteLaw ι) (event : Fin U × ι → Prop) {error : ℝ} (herror : 0 ≤ error)
    (hfailure : (law.prod inner).real (fun p => if event p then 1 else 0) ≤ error) :
    (∑ i, w i * inner.real (fun x => if event (i, x) then 1 else 0)) / (U : ℝ) ≤ 2 * error := by
  rw [original_weighted_event_identity hU w hsum law hlaw inner event]
  have hmeanNonneg : 0 ≤ weightMean w := by
    unfold weightMean
    exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun i _ => hw i))
  exact (mul_le_mul_of_nonneg_left hfailure hmeanNonneg).trans
    (mul_le_mul_of_nonneg_right hmean herror)

/-- Paper: b:sp-pol, b:sp-trans. All original row locations can be
integrated with arbitrary nonnegative original masses. Their genuine
constraint laws and their success events remain separate, and the complete
unnormalized exceptional mass is at most twice the original mass budget. -/
theorem original_weighted_fiber_event_bound {κ ι : Type*} [Fintype κ] [Fintype ι]
    {U : ℕ} (hU : 0 < U) (mass : κ → ℝ) (hmass : ∀ n, 0 ≤ mass n)
    (w : κ → Fin U → ℝ) (hw : ∀ n i, 0 ≤ w n i)
    (hsum : ∀ n, 0 < ∑ i, w n i) (hmean : ∀ n, weightMean (w n) ≤ 2)
    (law : κ → FiniteLaw (Fin U)) (hlaw : ∀ n i, (law n).weight i = w n i / ∑ j, w n j)
    (inner : FiniteLaw ι) (event : κ → Fin U × ι → Prop) {error budget : ℝ}
    (herror : 0 ≤ error) (hbudget : ∑ n, mass n ≤ budget)
    (hfailure : ∀ n, ((law n).prod inner).real (fun p => if event n p then 1 else 0) ≤ error) :
    (∑ n, mass n * ((∑ i, w n i * inner.real (fun x => if event n (i, x) then 1 else 0)) / (U : ℝ))) ≤
      2 * budget * error := by
  calc
    _ ≤ ∑ n, mass n * (2 * error) := Finset.sum_le_sum (fun n _ =>
      mul_le_mul_of_nonneg_left
        (original_weighted_event_bound hU (w n) (hw n) (hsum n) (hmean n)
          (law n) (hlaw n) inner (event n) herror (hfailure n)) (hmass n))
    _ = (∑ n, mass n) * (2 * error) := (Finset.sum_mul ..).symm
    _ ≤ budget * (2 * error) := mul_le_mul_of_nonneg_right hbudget (by positivity)
    _ = _ := by ring

end
end GelfondSarnak.Transfer.PolynomialRows
