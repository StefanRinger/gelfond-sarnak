module

public import GelfondSarnak.Transfer.OriginalPairData
public import GelfondSarnak.Transfer.PolynomialOriginalWindows

@[expose] public section

/-! # The original translated mean is dominated by the actual local contraction -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Targets PolynomialRows

/-- Paper: b:sp-trans. Exact Fubini under the original drawing
law takes the inner sample mean before taking the norm. The positive
outer masses and the original unnormalized weights remain unchanged. -/
theorem original_weighted_mean_norm_le {K U : ℕ} [Nonempty (Fin U)]
    {ι : Type*} [Fintype ι] (inner : FiniteLaw ι)
    (outer : Fin K → ℝ) (houter : ∀ n, 0 ≤ outer n)
    (weight : Fin K → Fin U → ℝ) (hweight : ∀ n u, 0 ≤ weight n u)
    (amplitude : Fin K → Fin U → ℂ) (value : Fin K → Fin U → ι → ℂ) :
    ‖∑ n, (outer n : ℂ) *
      ((FiniteLaw.uniform (Fin U)).prod inner).complex
        (fun p => (weight n p.1 : ℂ) * (amplitude n p.1 * value n p.1 p.2))‖ ≤
      ∑ n, outer n * ((∑ u, weight n u * ‖amplitude n u * inner.complex (value n u)‖) / U) := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro n _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (houter n), FiniteLaw.prod_complex]
  simp_rw [inner.complex_const_mul]
  apply mul_le_mul_of_nonneg_left _ (houter n)
  have h := (FiniteLaw.uniform (Fin U)).norm_complex_le
    (fun u => (weight n u : ℂ) * (amplitude n u * inner.complex (value n u)))
  simpa only [FiniteLaw.uniform_real, Fintype.card_fin, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (hweight n _), div_eq_mul_inv, mul_comm] using h

/-- Paper: b:sp-trans. The two unchanged finite uniform samples
give exactly the literal rectangular mean used in the local window theorem. -/
theorem original_rectangle_mean {Z T : ℕ} [Nonempty (Fin Z)] [Nonempty (Fin T)]
    (value : Fin Z → Fin T → ℂ) :
    ((FiniteLaw.uniform (Fin Z)).prod (FiniteLaw.uniform (Fin T))).complex
      (fun p => value p.1 p.2) =
      (∑ x, ∑ t, value x t) / ((Z : ℂ) * (T : ℂ)) := by
  rw [FiniteLaw.prod_complex, FiniteLaw.uniform_complex]
  simp only [FiniteLaw.uniform_complex, Fintype.card_fin, ← Finset.mul_sum]
  ring

/-- Paper: b:sp-trans. An exact identity of the original inner
mean with the local mean identifies the norm majorant with A's actual
contraction quantity. Amplitudes depend only on the original center and
draw, never on either local inner sample. -/
theorem original_weighted_mean_le_local_contraction {shape : LocalShape}
    (fixed : LocalFixed shape) (epsilon N : ℝ) (weights : LocalWeights shape)
    {K U : ℕ} [Nonempty (Fin U)] {ι : Type*} [Fintype ι] (inner : FiniteLaw ι)
    (outer : Fin K → ℝ) (houter : ∀ n, 0 ≤ outer n)
    (weight : Fin K → Fin U → ℝ) (hweight : ∀ n u, 0 ≤ weight n u)
    (datum : Fin K → Fin U → LocalDatum shape)
    (amplitude : Fin K → Fin U → ℂ) (value : Fin K → Fin U → ι → ℂ)
    (hinner : ∀ n u, inner.complex (value n u) = localInnerMean fixed epsilon N weights (datum n u)) :
    ‖∑ n, (outer n : ℂ) *
      ((FiniteLaw.uniform (Fin U)).prod inner).complex
        (fun p => (weight n p.1 : ℂ) * (amplitude n p.1 * value n p.1 p.2))‖ ≤
      localContractionQuantity fixed epsilon N weights (originalPairData outer houter weight hweight datum)
        (fun i => amplitude (originalPairEnumeration K U i).1 (originalPairEnumeration K U i).2) := by
  rw [originalPairData_contraction]
  have h := original_weighted_mean_norm_le inner outer houter weight hweight amplitude value
  simpa only [hinner] using h

/-- Paper: b:sp-trans, b:sp-pol. For actual translated polynomial
data the original signed digital phase has precisely the local mean.
Every floor channel remains inside the two original uniform sample
variables, including all inactive channels. -/
theorem polynomial_original_rectangle_mean {shape : LocalShape}
    (fixed : LocalFixed shape) (epsilon N : ℝ) (P : Polynomial ℝ)
    (hP : P.natDegree = shape.degree) (weights : LocalWeights shape)
    (multiplier : Fin shape.groups → ℝ) (hmultiplier : ∀ i, multiplier i ≠ 0)
    (position : LocalLabel shape → ℝ) (center : ℝ) (step returnModulus : ℕ)
    (hstep : 1 ≤ step) (hreturn : 1 ≤ returnModulus)
    (twist : Polynomial ℝ) (htwist : twist.natDegree ≤ shape.twistDegree)
    [Nonempty (Fin (localOuterLength N))]
    [Nonempty (Fin (localInnerLength fixed epsilon N))]
    (hQ : ∀ a, 2 ≤ localBaseRadix fixed epsilon N a)
    (hw : ∀ a j, weights a j 0 = 0)
    (hfloors : ∀ (x : Fin (localOuterLength N)) (t : Fin (localInnerLength fixed epsilon N))
      (label : LocalLabel shape),
      0 ≤ Int.floor (P.eval (multiplier label.1 *
        (center + ((x.val : ℝ) + (step : ℝ) * (t.val : ℝ))) + position label)) ∧
      Int.floor (P.eval (multiplier label.1 *
        (center + ((x.val : ℝ) + (step : ℝ) * (t.val : ℝ))) + position label)) <
        (localBaseRadix fixed epsilon N label.2.1 : ℤ) ^ localUpperHeight fixed epsilon N label.2.1) :
    ((FiniteLaw.uniform (Fin (localOuterLength N))).prod
      (FiniteLaw.uniform (Fin (localInnerLength fixed epsilon N)))).complex
      (fun p => originalPolynomialPhase shape P weights multiplier position twist
        (center + ((p.1.val : ℝ) + (step : ℝ) * (p.2.val : ℝ)))) =
      localInnerMean fixed epsilon N weights
        (polynomialLocalDatum shape P hP multiplier hmultiplier position center
          step returnModulus hstep hreturn twist htwist) := by
  rw [original_rectangle_mean (fun (x : Fin (localOuterLength N))
    (t : Fin (localInnerLength fixed epsilon N)) =>
      originalPolynomialPhase shape P weights multiplier position twist
        (center + ((x.val : ℝ) + (step : ℝ) * (t.val : ℝ))))]
  exact (polynomialLocalDatum_innerMean_eq_originalPhase fixed epsilon N P hP weights
    multiplier hmultiplier position center step returnModulus hstep hreturn twist htwist hQ hw
    (fun x t label => (hfloors x t label).1) (fun x t label => (hfloors x t label).2)).symm

end GelfondSarnak.Transfer
