module

public import GelfondSarnak.Drawing.Upper.Centres

@[expose] public section

/-! # The common support controls every listed integer monomial -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Drawing

open Fourier
open scoped BigOperators

/-- Paper: b:sp-upperdraw, b:sp-lowerdraw. A nonzero tent lies inside its defining arc. -/
theorem norm_lt_of_circleTent_ne_zero {rho : ℝ} (hrho : 0 < rho)
    (x : UnitAddCircle) (hx : circleTent rho x ≠ 0) : ‖x‖ < rho := by
  by_contra h
  exact hx (circleTent_eq_zero_of_le_norm hrho x (le_of_not_gt h))

/-- Paper: b:sp-upperdraw. Two support points make each listed coefficient nearly integral. -/
theorem tentWeight_support_coefficients {m B : ℕ} {rho : ℝ} (hrho : 0 < rho)
    (c : Fin m → ℝ) (u : Fin m → UnitAddCircle) (p p' : Fin B)
    (hp : tentWeight rho c u p ≠ 0) (hp' : tentWeight rho c u p' ≠ 0) (j : Fin m) :
    circleNorm (((p.val : ℝ) - p'.val) * c j) ≤ 2 * rho := by
  have hleft := norm_lt_of_circleTent_ne_zero hrho _
    ((Finset.prod_ne_zero_iff.mp hp) j (Finset.mem_univ _))
  have hright := norm_lt_of_circleTent_ne_zero hrho _
    ((Finset.prod_ne_zero_iff.mp hp') j (Finset.mem_univ _))
  have he : ((((p.val : ℝ) - p'.val) * c j : ℝ) : UnitAddCircle) =
      (((p.val : ℝ) * c j : ℝ) - u j) - (((p'.val : ℝ) * c j : ℝ) - u j) := by
    simp only [sub_mul, AddCircle.coe_sub]
    abel
  rw [circleNorm, he]
  exact (norm_sub_le _ _).trans (by linarith)

/-- Paper: b:sp-lowerdraw. The single-tent law contracts the discarded slope. -/
theorem singleTentWeight_support {B : ℕ} {rho : ℝ} (hrho : 0 < rho)
    (v : ℝ) (u : UnitAddCircle) (p p' : Fin B)
    (hp : singleTentWeight rho v u p ≠ 0) (hp' : singleTentWeight rho v u p' ≠ 0) :
    circleNorm (((p.val : ℝ) - p'.val) * v) ≤ 2 * rho := by
  have hleft := norm_lt_of_circleTent_ne_zero hrho _ hp
  have hright := norm_lt_of_circleTent_ne_zero hrho _ hp'
  have he : ((((p.val : ℝ) - p'.val) * v : ℝ) : UnitAddCircle) =
      (((p.val : ℝ) * v : ℝ) - u) - (((p'.val : ℝ) * v : ℝ) - u) := by
    simp only [sub_mul, AddCircle.coe_sub]
    abel
  rw [circleNorm, he]
  exact (norm_sub_le _ _).trans (by linarith)

/-- Paper: b:sp-upperdraw. A monomial takes integer values on integer tuples. -/
def integerMonomial {k : ℕ} (alpha : Fin k → ℕ) (z : Fin k → ℤ) : ℤ :=
  ∏ i, z i ^ alpha i

/-- Paper: b:sp-upperdraw. A list records all monomials, including repeated or zero coefficients. -/
def listedPolynomial {m k : ℕ} (c : Fin m → ℝ) (alpha : Fin m → Fin k → ℕ)
    (z : Fin k → ℤ) : ℝ := ∑ j, c j * (integerMonomial (alpha j) z : ℝ)

/-- Paper: b:sp-upperdraw. -/
theorem integerMonomial_cast {k : ℕ} (alpha : Fin k → ℕ) (z : Fin k → ℤ) :
    (integerMonomial alpha z : ℝ) = ∏ i, (z i : ℝ) ^ alpha i := by
  simp [integerMonomial]

/-- Paper: b:sp-upperdraw. A monomial of bounded total degree has the asserted uniform size. -/
theorem integerMonomial_bound {k d : ℕ} (alpha : Fin k → ℕ) (z : Fin k → ℤ)
    {U : ℝ} (hU : 1 ≤ U) (hz : ∀ i, |(z i : ℝ)| ≤ U) (hdegree : ∑ i, alpha i ≤ d) :
    ((integerMonomial alpha z).natAbs : ℝ) ≤ U ^ d := by
  rw [Nat.cast_natAbs, Int.cast_abs, integerMonomial_cast, Finset.abs_prod]
  simp_rw [abs_pow]
  calc
    (∏ i, |(z i : ℝ)| ^ alpha i) ≤ ∏ i, U ^ alpha i :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity)
        (fun i _ => pow_le_pow_left₀ (abs_nonneg _) (hz i) _)
    _ = U ^ ∑ i, alpha i := (Finset.prod_pow_eq_pow_sum _ _ _)
    _ ≤ U ^ d := pow_le_pow_right₀ hU hdegree

/-- Paper: b:sp-upperdraw. The selected support works simultaneously for every bounded integer
tuple. -/
theorem tentWeight_support_polynomial {m k B d : ℕ} {rho U : ℝ} (hrho : 0 < rho)
    (hU : 1 ≤ U) (c : Fin m → ℝ) (alpha : Fin m → Fin k → ℕ)
    (hdegree : ∀ j, ∑ i, alpha j i ≤ d) (u : Fin m → UnitAddCircle) (p p' : Fin B)
    (hp : tentWeight rho c u p ≠ 0) (hp' : tentWeight rho c u p' ≠ 0)
    (z : Fin k → ℤ) (hz : ∀ i, |(z i : ℝ)| ≤ U) :
    circleNorm (((p.val : ℝ) - p'.val) * listedPolynomial c alpha z) ≤
      2 * (m : ℝ) * rho * U ^ d := by
  have hterm (j : Fin m) :
      circleNorm (((p.val : ℝ) - p'.val) * (c j * (integerMonomial (alpha j) z : ℝ))) ≤
        U ^ d * (2 * rho) := by
    have he : ((p.val : ℝ) - p'.val) * (c j * (integerMonomial (alpha j) z : ℝ)) =
        (integerMonomial (alpha j) z : ℝ) * (((p.val : ℝ) - p'.val) * c j) := by ring
    rw [he]
    exact (circleNorm_int_mul_le _ _).trans
      (mul_le_mul (integerMonomial_bound (alpha j) z hU hz (hdegree j))
        (tentWeight_support_coefficients hrho c u p p' hp hp' j)
        (circleNorm_nonneg _) (by positivity))
  unfold listedPolynomial
  rw [Finset.mul_sum]
  calc
    circleNorm (∑ j, ((p.val : ℝ) - p'.val) * (c j * (integerMonomial (alpha j) z : ℝ))) ≤
        ∑ j, circleNorm (((p.val : ℝ) - p'.val) * (c j * (integerMonomial (alpha j) z : ℝ))) :=
      circleNorm_sum_le _ _
    _ ≤ ∑ _j : Fin m, U ^ d * (2 * rho) := Finset.sum_le_sum (fun j _ => hterm j)
    _ = _ := by simp; ring

/-- Paper: b:sp-upperdraw. The radius used for a degree bound `d = s - 1`. -/
def upperRadius (Q : ℕ) (U : ℝ) (d : ℕ) : ℝ := ((Q : ℝ) ^ 2)⁻¹ * (U ^ d)⁻¹

/-- Paper: b:sp-upperdraw. -/
theorem upperRadius_pos {Q : ℕ} (hQ : 0 < Q) {U : ℝ} (hU : 1 ≤ U) (d : ℕ) :
    0 < upperRadius Q U d := by
  unfold upperRadius
  positivity

/-- Paper: b:sp-upperdraw. -/
theorem upperRadius_le_half {Q : ℕ} (hQ : 2 ≤ Q) {U : ℝ} (hU : 1 ≤ U) (d : ℕ) :
    upperRadius Q U d ≤ 1 / 2 := by
  have hQreal : 2 ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hQpow : 4 ≤ (Q : ℝ) ^ 2 := by nlinarith
  have hUinv : (U ^ d)⁻¹ ≤ 1 := (inv_le_one₀ (by positivity)).2 (one_le_pow₀ hU)
  unfold upperRadius
  calc
    ((Q : ℝ) ^ 2)⁻¹ * (U ^ d)⁻¹ ≤ ((Q : ℝ) ^ 2)⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left hUinv (by positivity)
    _ ≤ 1 / 2 := by rw [mul_one, inv_eq_one_div]; apply (div_le_iff₀ (by positivity)).2; nlinarith

/-- Paper: b:sp-upperdraw. Substituting the chosen radius gives the exact stated support bound. -/
theorem upperRadius_support_bound {m k B d Q : ℕ} (hQ : 0 < Q) {U : ℝ}
    (hU : 1 ≤ U) (c : Fin m → ℝ) (alpha : Fin m → Fin k → ℕ)
    (hdegree : ∀ j, ∑ i, alpha j i ≤ d) (u : Fin m → UnitAddCircle) (p p' : Fin B)
    (hp : tentWeight (upperRadius Q U d) c u p ≠ 0)
    (hp' : tentWeight (upperRadius Q U d) c u p' ≠ 0)
    (z : Fin k → ℤ) (hz : ∀ i, |(z i : ℝ)| ≤ U) :
    circleNorm (((p.val : ℝ) - p'.val) * listedPolynomial c alpha z) ≤ 2 * (m : ℝ) / (Q : ℝ) ^ 2 := by
  have h := tentWeight_support_polynomial (upperRadius_pos hQ hU d) hU c alpha hdegree u p p' hp hp' z hz
  have hUne : U ^ d ≠ 0 := (pow_pos (by linarith) d).ne'
  convert h using 1
  unfold upperRadius
  field_simp

end GelfondSarnak.Drawing
