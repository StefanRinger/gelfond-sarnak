import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Quantitative coefficients from actual separated interpolation nodes

The actual Lagrange identity is expanded. Every coefficient of the true
root product is bounded by the product of `1 + |node|`, and every actual
basis denominator is bounded below by the full separation product. The
node family and all interpolation values remain explicit.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Polynomial
open scoped BigOperators

namespace GelfondSarnak.PowerTransfer

private theorem coeff_mul_linear_abs_bound (P : ℝ[X]) (v bound : ℝ)
    (hbound : 0 ≤ bound) (hcoeff : ∀ k : ℕ, |P.coeff k| ≤ bound) (k : ℕ) :
    |((X - C v) * P).coeff k| ≤ (1 + |v|) * bound := by
  rw [sub_mul, Polynomial.coeff_sub]
  cases k with
  | zero =>
      rw [Polynomial.coeff_X_mul_zero, Polynomial.coeff_C_mul,
        zero_sub, abs_neg, abs_mul]
      exact (mul_le_mul_of_nonneg_left (hcoeff 0) (abs_nonneg v)).trans
        (by nlinarith)
  | succ k =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      have htriangle := abs_sub_le (P.coeff k) 0 (v * P.coeff (k + 1))
      simp only [sub_zero, zero_sub, abs_neg, abs_mul] at htriangle
      calc
        _ ≤ |P.coeff k| + |v| * |P.coeff (k + 1)| := htriangle
        _ ≤ bound + |v| * bound := add_le_add (hcoeff k)
          (mul_le_mul_of_nonneg_left (hcoeff (k + 1)) (abs_nonneg v))
        _ = _ := by ring

/-- Paper: b:sp-analytic. Every coefficient of the literal root
product is bounded by the product of the actual node magnitudes plus one.
The bound includes the empty product and all coefficient indices. -/
theorem root_product_coefficient_abs_le {ι : Type*} [DecidableEq ι]
    (nodes : Finset ι) (value : ι → ℝ) (k : ℕ) :
    |(∏ i ∈ nodes, (X - C (value i) : ℝ[X])).coeff k| ≤
      ∏ i ∈ nodes, (1 + |value i|) := by
  induction nodes using Finset.induction_on generalizing k with
  | empty =>
      by_cases hk : k = 0
      · subst k
        norm_num
      · simp [Polynomial.coeff_one, hk]
  | @insert i nodes hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      exact coeff_mul_linear_abs_bound _ (value i) _
        (Finset.prod_nonneg (fun j _ => by positivity)) ih k

/-- Paper: b:sp-analytic. A common node bound controls every
coefficient of the genuine product by `(1 + bound)^card`, without an
additional combinatorial factor or a degree restriction on the index. -/
theorem root_product_coefficient_abs_le_pow {ι : Type*} [DecidableEq ι]
    (nodes : Finset ι) (value : ι → ℝ) (bound : ℝ) (hbound : 0 ≤ bound)
    (hvalue : ∀ i ∈ nodes, |value i| ≤ bound) (k : ℕ) :
    |(∏ i ∈ nodes, (X - C (value i) : ℝ[X])).coeff k| ≤
      (1 + bound) ^ nodes.card := by
  apply (root_product_coefficient_abs_le nodes value k).trans
  have hproduct : (∏ i ∈ nodes, (1 + |value i|)) ≤
      ∏ _i ∈ nodes, (1 + bound) := by
    apply Finset.prod_le_prod₀
    · intro i _
      positivity
    · intro i hi
      linarith [hvalue i hi]
  simpa only [Finset.prod_const] using hproduct

private theorem abs_finite_product {ι : Type*} [DecidableEq ι]
    (nodes : Finset ι) (value : ι → ℝ) :
    |∏ i ∈ nodes, value i| = ∏ i ∈ nodes, |value i| := by
  induction nodes using Finset.induction_on with
  | empty => simp
  | @insert i nodes hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi, abs_mul, ih]

/-- Paper: b:sp-analytic. The actual Lagrange denominator at
one original node has the full product lower bound from pairwise separation. -/
theorem lagrange_denominator_abs_lower {ι : Type*} [DecidableEq ι]
    (nodes : Finset ι) (value : ι → ℝ) (separation : ℝ)
    (hseparation : 0 < separation)
    (hdistance : ∀ i ∈ nodes, ∀ j ∈ nodes, j ≠ i →
      separation ≤ |value i - value j|) (i : ι) (hi : i ∈ nodes) :
    separation ^ (nodes.card - 1) ≤ |∏ j ∈ nodes.erase i, (value i - value j)| := by
  rw [abs_finite_product]
  have hproduct : (∏ _j ∈ nodes.erase i, separation) ≤
      ∏ j ∈ nodes.erase i, |value i - value j| := by
    apply Finset.prod_le_prod₀
    · intro j _
      exact hseparation.le
    · intro j hj
      exact hdistance i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
  simpa only [Finset.prod_const, Finset.card_erase_of_mem hi] using hproduct

/-- Paper: b:sp-analytic. Actual values at separated bounded
nodes give the quantitative Lagrange bound for every coefficient:
`card * valueBound * ((1 + nodeBound) / separation)^(card - 1)`.
The original polynomial degree hypothesis is the literal `degree < card`,
so the zero polynomial and the empty interpolation family are included. -/
theorem lagrange_coefficient_abs_bound {ι : Type*} [DecidableEq ι]
    (nodes : Finset ι) (value : ι → ℝ) (P : ℝ[X])
    (hinjective : Set.InjOn value nodes) (hdegree : P.degree < nodes.card)
    (nodeBound valueBound separation : ℝ)
    (hnodeBound : 0 ≤ nodeBound) (hvalueBound : 0 ≤ valueBound)
    (hseparation : 0 < separation)
    (hnodes : ∀ i ∈ nodes, |value i| ≤ nodeBound)
    (hvalues : ∀ i ∈ nodes, |P.eval (value i)| ≤ valueBound)
    (hdistance : ∀ i ∈ nodes, ∀ j ∈ nodes, j ≠ i →
      separation ≤ |value i - value j|) (k : ℕ) :
    |P.coeff k| ≤ (nodes.card : ℝ) * valueBound *
      ((1 + nodeBound) / separation) ^ (nodes.card - 1) := by
  have hinterpolation : P = ∑ i ∈ nodes,
      C (P.eval (value i) / ∏ j ∈ nodes.erase i, (value i - value j)) *
        (∏ j ∈ nodes.erase i, (X - C (value j))) :=
    (Lagrange.eq_interpolate hinjective hdegree).trans
      (Lagrange.interpolate_eq_sum (fun i => P.eval (value i)))
  have hcoeff := congrArg (fun F : ℝ[X] => F.coeff k) hinterpolation
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul] at hcoeff
  have hterm (i : ι) (hi : i ∈ nodes) :
      |(P.eval (value i) / ∏ j ∈ nodes.erase i, (value i - value j)) *
        (∏ j ∈ nodes.erase i, (X - C (value j) : ℝ[X])).coeff k| ≤
        valueBound * ((1 + nodeBound) / separation) ^ (nodes.card - 1) := by
    have hdenominator := lagrange_denominator_abs_lower nodes value separation
      hseparation hdistance i hi
    have hdenominatorPos := (pow_pos hseparation (nodes.card - 1)).trans_le hdenominator
    have hquotient :
        |P.eval (value i) / ∏ j ∈ nodes.erase i, (value i - value j)| ≤
          valueBound / separation ^ (nodes.card - 1) := by
      rw [abs_div]
      exact (div_le_div_of_nonneg_right (hvalues i hi) hdenominatorPos.le).trans
        (div_le_div_of_nonneg_left hvalueBound (pow_pos hseparation _) hdenominator)
    have hproduct :
        |(∏ j ∈ nodes.erase i, (X - C (value j) : ℝ[X])).coeff k| ≤
          (1 + nodeBound) ^ (nodes.card - 1) := by
      simpa only [Finset.card_erase_of_mem hi] using
        root_product_coefficient_abs_le_pow (nodes.erase i) value nodeBound hnodeBound
          (fun j hj => hnodes j (Finset.mem_of_mem_erase hj)) k
    rw [abs_mul]
    apply (mul_le_mul hquotient hproduct (abs_nonneg _)
      (div_nonneg hvalueBound (pow_nonneg hseparation.le _))).trans_eq
    rw [div_pow]
    ring
  rw [hcoeff]
  calc
    _ ≤ ∑ i ∈ nodes,
        |(P.eval (value i) / ∏ j ∈ nodes.erase i, (value i - value j)) *
          (∏ j ∈ nodes.erase i, (X - C (value j) : ℝ[X])).coeff k| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ nodes,
        valueBound * ((1 + nodeBound) / separation) ^ (nodes.card - 1) :=
      Finset.sum_le_sum (fun i hi => hterm i hi)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring

end GelfondSarnak.PowerTransfer
