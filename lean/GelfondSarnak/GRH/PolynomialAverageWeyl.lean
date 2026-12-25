import GelfondSarnak.GRH.LinearMinorPacking
import GelfondSarnak.Differencing.Weyl

/-! # The actual averaged Weyl kernel

Every independent increment and the original interval boundary error are
retained. This gives the averaged kernel needed by the classical rational
method, without assuming pointwise separation of all product slopes.
-/

set_option autoImplicit false

namespace GelfondSarnak.GRH

noncomputable section

open Polynomial
open scoped BigOperators

/-- Paper: a:classical-weyl-log. The exact geometric bound can be
written using the capped reciprocal kernel, including integral slopes. -/
theorem norm_intervalMean_linear_le_kernel {length : ℕ} (hlength : 0 < length)
    (start : ℤ) (alpha beta : ℝ) :
    ‖intervalMean start length (fun n => e (alpha * (n : ℝ) + beta))‖ ≤
      linearMinorKernel (length : ℝ) alpha / (length : ℝ) := by
  have hlengthReal : (0 : ℝ) < length := by exact_mod_cast hlength
  have htrivial := norm_intervalMean_le start length
    (fun n => e (alpha * (n : ℝ) + beta)) (fun n => (norm_e _).le)
  by_cases hzero : circleNorm alpha = 0
  · simpa only [linearMinorKernel, truncatedReciprocal, hzero, ite_true,
      div_self hlengthReal.ne'] using htrivial
  · have halpha : 0 < circleNorm alpha :=
      lt_of_le_of_ne (circleNorm_nonneg _) (Ne.symm hzero)
    have hgeometric := norm_intervalMean_linear_le hlength start alpha beta halpha
    simp only [linearMinorKernel, truncatedReciprocal, if_neg hzero]
    apply (le_div_iff₀ hlengthReal).mpr
    apply le_min
    · simpa only [one_mul] using mul_le_mul_of_nonneg_right htrivial hlengthReal.le
    · calc
        _ ≤ (1 / (2 * (length : ℝ) * circleNorm alpha)) * (length : ℝ) :=
          mul_le_mul_of_nonneg_right hgeometric hlengthReal.le
        _ = 1 / (2 * circleNorm alpha) := by field_simp <;> ring
        _ ≤ (circleNorm alpha)⁻¹ := by
          simpa only [one_div] using one_div_le_one_div_of_le halpha
            (show circleNorm alpha ≤ 2 * circleNorm alpha by linarith)

/-- Paper: a:classical-weyl-log. Each actual polynomial cube has the
geometric kernel of its product slope. Zero increments remain inside the
kernel and therefore require no unjustified separation hypothesis. -/
theorem norm_polynomialCubeMean_le_kernel {bound count length : ℕ}
    (samples : DrawSamples bound count) (polynomial : Polynomial ℝ)
    (hdegree : polynomial.natDegree ≤ count + 1) (start : ℤ)
    (hlength : 0 < length) :
    ‖intervalMean start length
        (drawCube samples (fun n => e (polynomial.eval (n : ℝ))))‖ ≤
      linearMinorKernel (length : ℝ)
        (((count + 1).factorial : ℝ) * polynomial.coeff (count + 1) *
          ∏ i, ((drawVector samples i).natAbs : ℝ)) / (length : ℝ) := by
  have hphase : drawCube samples (fun n => e (polynomial.eval (n : ℝ))) =
      fun n : ℤ => e (((-1 : ℝ) ^ count * ((count + 1).factorial : ℝ) *
        polynomial.coeff (count + 1) * ∏ i, (drawVector samples i : ℝ)) * (n : ℝ) +
          (drawPolynomial samples polynomial).coeff 0) := by
    funext n
    rw [drawCube_polynomial]
    apply congrArg e
    have heval := congrArg (fun p : Polynomial ℝ => p.eval (n : ℝ))
      (drawPolynomial_linear samples polynomial hdegree)
    simpa only [eval_add, eval_mul, eval_C, eval_X] using heval
  rw [hphase]
  have h := norm_intervalMean_linear_le_kernel hlength start
    ((-1 : ℝ) ^ count * ((count + 1).factorial : ℝ) * polynomial.coeff (count + 1) *
      ∏ i, (drawVector samples i : ℝ)) ((drawPolynomial samples polynomial).coeff 0)
  have hcircle :
      circleNorm ((-1 : ℝ) ^ count * ((count + 1).factorial : ℝ) *
        polynomial.coeff (count + 1) * ∏ i, (drawVector samples i : ℝ)) =
      circleNorm (((count + 1).factorial : ℝ) * polynomial.coeff (count + 1) *
        ∏ i, ((drawVector samples i).natAbs : ℝ)) := by
    simpa only [mul_assoc] using
      circleNorm_signed_product (((count + 1).factorial : ℝ) *
        polynomial.coeff (count + 1)) (drawVector samples)
  simpa only [linearMinorKernel, hcircle] using h

/-- Paper: a:classical-weyl-log. The genuine independent product law
averages the product-slope kernels, with no maximum or pointwise gap
substituted for the average. -/
theorem polynomial_drawnCubeMean_le_kernel {bound length : ℕ}
    (laws : List (FiniteLaw (Fin bound))) (polynomial : Polynomial ℝ)
    (hdegree : polynomial.natDegree ≤ laws.length + 1) (start : ℤ)
    (hlength : 0 < length) :
    (drawnCubeMean start length laws (fun n => e (polynomial.eval (n : ℝ)))).re ≤
      (drawProductLaw laws).real (fun samples =>
        linearMinorKernel (length : ℝ)
          (((laws.length + 1).factorial : ℝ) * polynomial.coeff (laws.length + 1) *
            ∏ i, ((drawVector samples i).natAbs : ℝ)) / (length : ℝ)) := by
  unfold drawnCubeMean
  rw [FiniteLaw.complex_re]
  apply (drawProductLaw laws).real_mono
  intro samples
  exact (Complex.re_le_norm _).trans
    (norm_polynomialCubeMean_le_kernel samples polynomial hdegree start hlength)

/-- Paper: a:classical-weyl-log. The complete averaged interval
differencing inequality keeps all independent increments and the exact
L1 boundary term. Bounding this explicit kernel average is the remaining
classical arithmetic step. -/
theorem interval_weyl_average_kernel {bound length : ℕ}
    (firstLaw : FiniteLaw (Fin bound)) (laws : List (FiniteLaw (Fin bound)))
    (polynomial : Polynomial ℝ) (hdegree : polynomial.natDegree ≤ (firstLaw :: laws).length + 1)
    (start : ℤ) (hlength : 0 < length) :
    ‖intervalMean start length (fun n => e (polynomial.eval (n : ℝ)))‖ ^
        (2 ^ (firstLaw :: laws).length) ≤
      (drawProductLaw (firstLaw :: laws)).real (fun samples =>
        linearMinorKernel (length : ℝ)
          ((((firstLaw :: laws).length + 1).factorial : ℝ) *
            polynomial.coeff ((firstLaw :: laws).length + 1) *
              ∏ i, ((drawVector samples i).natAbs : ℝ)) / (length : ℝ)) +
        vdError (firstLaw :: laws).length bound length := by
  have hdifferencing := interval_vanDerCorput firstLaw laws start hlength
    (fun n => e (polynomial.eval (n : ℝ))) (fun n => (norm_e _).le)
  have hkernel := polynomial_drawnCubeMean_le_kernel (firstLaw :: laws)
    polynomial hdegree start hlength
  exact hdifferencing.trans (add_le_add hkernel le_rfl)

end

end GelfondSarnak.GRH
