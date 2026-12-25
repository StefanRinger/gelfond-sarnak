import GelfondSarnak.Power.Taylor
import GelfondSarnak.Targets.WindowTransfer
import Mathlib.Algebra.Polynomial.Taylor

/-!
# The actual polynomial models of the original power inputs

The real Taylor sum is represented as an ordinary polynomial with exactly its
original coefficients. The one-group model shifts by the actual position
divided by the multiplier. The two-group model uses the supplied Taylor orders
and the actual position powers. Both evaluations agree with the literal models
in `Targets.windowOriginalModel`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Classical Polynomial
open scoped BigOperators

namespace GelfondSarnak.PowerTransfer

/-- The genuine Taylor polynomial in its local displacement variable. -/
def powerTaylorPolynomial (c : ℝ) (degree : ℕ) (center : ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range (degree + 1),
    monomial j (powerBinomial c j * center ^ (c - j))

/-- Paper: b:sp-pbox. The polynomial representation evaluates to
the original real Taylor sum at every displacement. -/
theorem powerTaylorPolynomial_eval (c : ℝ) (degree : ℕ) (center z : ℝ) :
    (powerTaylorPolynomial c degree center).eval z = powerTaylor c degree center z := by
  simp only [powerTaylorPolynomial, Polynomial.eval_finset_sum,
    Polynomial.eval_monomial, powerTaylor]

/-- Paper: b:sp-pbox. Every Taylor coefficient retains its actual
generalized binomial factor and original center power. -/
theorem powerTaylorPolynomial_coeff (c : ℝ) (degree : ℕ) (center : ℝ)
    {j : ℕ} (hj : j ≤ degree) :
    (powerTaylorPolynomial c degree center).coeff j =
      powerBinomial c j * center ^ (c - j) := by
  simp only [powerTaylorPolynomial, Polynomial.finset_sum_coeff,
    Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i hi hij
    simp [hij]
  · simp [Finset.mem_range, show j < degree + 1 by omega]

/-- Paper: b:sp-pbox. The true Taylor cutoff bounds the actual
polynomial degree without using an auxiliary row cutoff. -/
theorem powerTaylorPolynomial_natDegree_le (c : ℝ) (degree : ℕ) (center : ℝ) :
    (powerTaylorPolynomial c degree center).natDegree ≤ degree := by
  apply Polynomial.natDegree_sum_le_of_forall_le (Finset.range (degree + 1))
  intro j hj
  exact (Polynomial.natDegree_monomial_le _).trans
    (by have := Finset.mem_range.mp hj; omega)

/-- Paper: b:sp-pbox. Generalized binomial coefficients of a
nonintegral exponent never vanish at a finite Taylor order. -/
theorem powerBinomial_ne_zero {c : ℝ}
    (hc : c ∉ Set.range (Int.cast : ℤ → ℝ)) (j : ℕ) :
    powerBinomial c j ≠ 0 := by
  exact div_ne_zero (fallingCoefficient_ne_zero hc j)
    (by exact_mod_cast (Nat.factorial_pos j).ne')

/-- Paper: b:sp-pbox. On the original positive center domain,
the Taylor polynomial has its exact selected local degree. -/
theorem powerTaylorPolynomial_exactDegree {c center : ℝ}
    (hc : c ∉ Set.range (Int.cast : ℤ → ℝ)) (hcenter : 0 < center)
    (degree : ℕ) :
    (powerTaylorPolynomial c degree center).natDegree = degree := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (powerTaylorPolynomial_natDegree_le c degree center)
  rw [powerTaylorPolynomial_coeff c degree center le_rfl]
  exact mul_ne_zero (powerBinomial_ne_zero hc degree)
    (Real.rpow_pos_of_pos hcenter _).ne'

/-- The original one-group Taylor model, with its genuine position. -/
def powerTypeIPolynomial (c scale : ℝ) (degree : ℕ)
    (center multiplier position : ℝ) : ℝ[X] :=
  C (scale * multiplier ^ c) *
    taylor (position / multiplier) (powerTaylorPolynomial c degree center)

/-- Paper: b:sp-pbox. The one-group polynomial evaluates at the
literal displacement `z + position / multiplier`. -/
theorem powerTypeIPolynomial_eval (c scale : ℝ) (degree : ℕ)
    (center multiplier position z : ℝ) :
    (powerTypeIPolynomial c scale degree center multiplier position).eval z =
      scale * multiplier ^ c *
        powerTaylor c degree center (z + position / multiplier) := by
  simp only [powerTypeIPolynomial, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.taylor_eval, powerTaylorPolynomial_eval, add_comm]

/-- Paper: b:sp-pbox. Original positions do not increase the
one-group polynomial degree. -/
theorem powerTypeIPolynomial_natDegree_le (c scale : ℝ) (degree : ℕ)
    (center multiplier position : ℝ) :
    (powerTypeIPolynomial c scale degree center multiplier position).natDegree ≤ degree := by
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  rw [Polynomial.natDegree_taylor]
  exact powerTaylorPolynomial_natDegree_le c degree center

private theorem coeff_taylor_of_natDegree_eq (P : ℝ[X]) {degree : ℕ}
    (hdegree : P.natDegree = degree) (shift : ℝ) :
    (taylor shift P).coeff degree = P.coeff degree := by
  rw [← hdegree, Polynomial.coeff_taylor_natDegree, Polynomial.coeff_natDegree]

/-- Paper: b:sp-pbox. The top coefficient of the original
one-group model is independent of its genuine position. -/
theorem powerTypeIPolynomial_top {c center : ℝ}
    (hc : c ∉ Set.range (Int.cast : ℤ → ℝ)) (hcenter : 0 < center)
    (scale : ℝ) (degree : ℕ) (multiplier position : ℝ) :
    (powerTypeIPolynomial c scale degree center multiplier position).coeff degree =
      scale * multiplier ^ c * powerBinomial c degree * center ^ (c - degree) := by
  have hdegree := powerTaylorPolynomial_exactDegree hc hcenter degree
  unfold powerTypeIPolynomial
  rw [Polynomial.coeff_C_mul, coeff_taylor_of_natDegree_eq _ hdegree,
    powerTaylorPolynomial_coeff c degree center le_rfl]
  ring

/-- Paper: b:sp-pbox. The original positive multiplier and
nonzero scale preserve the exact one-group local degree. -/
theorem powerTypeIPolynomial_exactDegree {c center scale multiplier : ℝ}
    (hc : c ∉ Set.range (Int.cast : ℤ → ℝ)) (hcenter : 0 < center)
    (hscale : scale ≠ 0) (hmultiplier : 0 < multiplier)
    (degree : ℕ) (position : ℝ) :
    (powerTypeIPolynomial c scale degree center multiplier position).natDegree = degree := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (powerTypeIPolynomial_natDegree_le c scale degree center multiplier position)
  rw [powerTypeIPolynomial_top hc hcenter scale degree multiplier position]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hscale
    (Real.rpow_pos_of_pos hmultiplier _).ne') (powerBinomial_ne_zero hc degree))
    (Real.rpow_pos_of_pos hcenter _).ne'

/-- The original two-group Taylor model with the fixed order list. -/
def powerTypeIIPolynomial (c scale : ℝ) (cutoff : ℕ) (order : ℕ → ℕ)
    (center multiplier position : ℝ) : ℝ[X] :=
  ∑ h ∈ Finset.range (cutoff + 1),
    C (position ^ h * scale * powerBinomial c h * multiplier ^ (c - h)) *
      powerTaylorPolynomial (c - h) (order h) center

/-- Paper: b:sp-pbox. The two-group polynomial evaluates to
the original double Taylor model with all actual position powers. -/
theorem powerTypeIIPolynomial_eval (c scale : ℝ) (cutoff : ℕ)
    (order : ℕ → ℕ) (center multiplier position z : ℝ) :
    (powerTypeIIPolynomial c scale cutoff order center multiplier position).eval z =
      ∑ h ∈ Finset.range (cutoff + 1),
        position ^ h * scale * powerBinomial c h * multiplier ^ (c - h) *
          powerTaylor (c - h) (order h) center z := by
  simp only [powerTypeIIPolynomial, Polynomial.eval_finset_sum,
    Polynomial.eval_mul, Polynomial.eval_C, powerTaylorPolynomial_eval]

/-- Paper: b:sp-pbox. The actual selected order inequalities
bound every term of the two-group model by the common local degree. -/
theorem powerTypeIIPolynomial_natDegree_le (c scale : ℝ) (cutoff degree : ℕ)
    (order : ℕ → ℕ) (horder : ∀ h ≤ cutoff, order h ≤ degree - h)
    (center multiplier position : ℝ) :
    (powerTypeIIPolynomial c scale cutoff order center multiplier position).natDegree ≤ degree := by
  apply Polynomial.natDegree_sum_le_of_forall_le (Finset.range (cutoff + 1))
  intro h hh
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  exact (powerTaylorPolynomial_natDegree_le (c - h) (order h) center).trans
    ((horder h (by have := Finset.mem_range.mp hh; omega)).trans (Nat.sub_le _ _))

/-- Paper: b:sp-pbox. Only the original position order zero
contributes to the top local coefficient of the two-group model. -/
theorem powerTypeIIPolynomial_top (c scale : ℝ) (cutoff degree : ℕ)
    (hdegree : 1 ≤ degree) (order : ℕ → ℕ) (hzero : order 0 = degree)
    (horder : ∀ h ≤ cutoff, order h ≤ degree - h)
    (center multiplier position : ℝ) :
    (powerTypeIIPolynomial c scale cutoff order center multiplier position).coeff degree =
      scale * multiplier ^ c * powerBinomial c degree * center ^ (c - degree) := by
  unfold powerTypeIIPolynomial
  rw [Polynomial.finset_sum_coeff, Finset.sum_eq_single 0]
  · simp only [Polynomial.coeff_C_mul, pow_zero, one_mul, Nat.cast_zero,
      sub_zero, hzero, powerTaylorPolynomial_coeff c degree center le_rfl]
    have hbinomial : powerBinomial c 0 = 1 := by simp [powerBinomial, fallingCoefficient]
    rw [hbinomial]
    ring
  · intro h hh hne
    have hlt : order h < degree := by
      have hord := horder h (by have := Finset.mem_range.mp hh; omega)
      omega
    have hcoeff : (powerTaylorPolynomial (c - h) (order h) center).coeff degree = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt
        ((powerTaylorPolynomial_natDegree_le (c - h) (order h) center).trans_lt hlt)
    rw [Polynomial.coeff_C_mul, hcoeff, mul_zero]
  · simp

/-- Paper: b:sp-pbox. With the original order-zero choice, the
two-group model has exactly the selected positive local degree. -/
theorem powerTypeIIPolynomial_exactDegree {c center scale multiplier : ℝ}
    (hc : c ∉ Set.range (Int.cast : ℤ → ℝ)) (hcenter : 0 < center)
    (hscale : scale ≠ 0) (hmultiplier : 0 < multiplier)
    (cutoff degree : ℕ) (hdegree : 1 ≤ degree) (order : ℕ → ℕ)
    (hzero : order 0 = degree) (horder : ∀ h ≤ cutoff, order h ≤ degree - h)
    (position : ℝ) :
    (powerTypeIIPolynomial c scale cutoff order center multiplier position).natDegree = degree := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (powerTypeIIPolynomial_natDegree_le c scale cutoff degree order horder center multiplier position)
  rw [powerTypeIIPolynomial_top c scale cutoff degree hdegree order hzero horder]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hscale
    (Real.rpow_pos_of_pos hmultiplier _).ne') (powerBinomial_ne_zero hc degree))
    (Real.rpow_pos_of_pos hcenter _).ne'

/-- Paper: b:sp-pbox, window:substitution. Both polynomial models match the original power
model of the window transfer. -/
theorem windowOriginalModel_power_eq_polynomial {q : ℕ} {scale c : ℝ}
    {hscale : 0 < scale} {hc : 1 < c} {hnoninteger : ∀ z : ℤ, c ≠ (z : ℝ)}
    {positions : Finset ℕ} {twistDegree : ℕ}
    (template : Targets.WindowTemplate q
      (.power scale c hscale hc hnoninteger) positions twistDegree)
    (multiplier : ℕ) (center : ℤ) (position : ℕ) (z : ℝ) :
    Targets.windowOriginalModel template multiplier center position z =
      (if template.shape.groups = 1 then
        powerTypeIPolynomial c scale template.shape.degree center multiplier position
      else
        powerTypeIIPolynomial c scale ⌊c⌋₊ template.powerOrder center multiplier position).eval z := by
  simp only [Targets.windowOriginalModel]
  split_ifs
  · rw [powerTypeIPolynomial_eval]
    rfl
  · rw [powerTypeIIPolynomial_eval]
    rfl

end GelfondSarnak.PowerTransfer
