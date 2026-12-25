module

public import GelfondSarnak.Differencing.Polynomial
public import GelfondSarnak.Differencing.UniformDraws
public import GelfondSarnak.Differencing.Linear

@[expose] public section

/-!
# Quantitative interval Weyl differencing

All independent draws are kept under their original laws. The zero event
is paid for by a finite union bound; the remaining phases are exactly linear.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak

open Polynomial
open scoped BigOperators ComplexConjugate

/-- Paper: a:weyl. Circle distance is unchanged when two real numbers have equal absolute values. -/
theorem circleNorm_eq_of_abs_eq {x y : ℝ} (h : |x| = |y|) : circleNorm x = circleNorm y := by
  rcases abs_eq_abs.1 h with h | h
  · rw [h]
  · rw [h, circleNorm_neg]

/-- Paper: a:weyl. Signs in all sampled increments disappear from the final slope's circle distance.
-/
theorem circleNorm_signed_product {a : ℕ} (α : ℝ) (b : Fin a → ℤ) :
    circleNorm ((-1 : ℝ) ^ a * α * ∏ i, (b i : ℝ)) =
      circleNorm (α * ∏ i, ((b i).natAbs : ℝ)) := by
  apply circleNorm_eq_of_abs_eq
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Finset.abs_prod,
    Nat.cast_natAbs, Int.cast_abs, abs_abs]

/-- Paper: a:weyl. Every nonzero sampled polynomial cube has the geometric linear bound. -/
theorem norm_polynomialCubeMean_le {B a L : ℕ} (t : DrawSamples B a)
    (P : ℝ[X]) (hP : P.natDegree ≤ a + 1) (A : ℤ) (hL : 0 < L)
    (gap : ℝ) (hgap : 0 < gap)
    (hsep : ∀ h : Fin a → ℕ, (∀ i, 1 ≤ h i ∧ h i ≤ B) →
      gap ≤ circleNorm (((a + 1).factorial : ℝ) * P.coeff (a + 1) * ∏ i, (h i : ℝ)))
    (ht : ¬ drawHasZero t) :
    ‖intervalMean A L (drawCube t (fun y => e (P.eval (y : ℝ))))‖ ≤ 1 / (2 * L * gap) := by
  have hn : ∀ i, drawVector t i ≠ 0 := by
    simpa only [drawHasZero_iff, not_exists] using ht
  have hr : ∀ i, 1 ≤ (drawVector t i).natAbs ∧ (drawVector t i).natAbs ≤ B := by
    intro i
    exact ⟨by have hi := hn i; omega, drawVector_natAbs_le t i⟩
  have hs := hsep (fun i => (drawVector t i).natAbs) hr
  have he := circleNorm_signed_product (((a + 1).factorial : ℝ) * P.coeff (a + 1)) (drawVector t)
  rw [← he] at hs
  have hc : drawCube t (fun y => e (P.eval (y : ℝ))) =
      fun y : ℤ => e (((-1 : ℝ) ^ a * ((a + 1).factorial : ℝ) * P.coeff (a + 1) *
        ∏ i, (drawVector t i : ℝ)) * (y : ℝ) + (drawPolynomial t P).coeff 0) := by
    funext y
    rw [drawCube_polynomial]
    apply congrArg e
    have heval := congrArg (fun R : ℝ[X] => R.eval (y : ℝ)) (drawPolynomial_linear t P hP)
    simpa only [eval_add, eval_mul, eval_C, eval_X] using heval
  rw [hc]
  apply norm_intervalMean_linear_le_of_lower hL A _ _ gap hgap
  simpa only [mul_assoc] using hs

/-- Paper: a:weyl. The averaged polynomial cube is bounded by the zero-event cost and linear decay.
-/
theorem polynomial_drawnCubeMean_le {B a L : ℕ} (hB : 0 < B)
    (P : ℝ[X]) (hP : P.natDegree ≤ a + 1) (A : ℤ) (hL : 0 < L)
    (gap : ℝ) (hgap : 0 < gap)
    (hsep : ∀ h : Fin a → ℕ, (∀ i, 1 ≤ h i ∧ h i ≤ B) →
      gap ≤ circleNorm (((a + 1).factorial : ℝ) * P.coeff (a + 1) * ∏ i, (h i : ℝ))) :
    letI : NeZero B := ⟨hB.ne'⟩
    (drawnCubeMean A L (List.replicate a (FiniteLaw.uniform (Fin B)))
      (fun y => e (P.eval (y : ℝ)))).re ≤ a / (B : ℝ) + 1 / (2 * L * gap) := by
  classical
  letI : NeZero B := ⟨hB.ne'⟩
  let ps := List.replicate a (FiniteLaw.uniform (Fin B))
  have hlen : ps.length = a := List.length_replicate ..
  have hpn : P.natDegree ≤ ps.length + 1 := by rw [hlen]; exact hP
  have hsn : ∀ h : Fin ps.length → ℕ, (∀ i, 1 ≤ h i ∧ h i ≤ B) →
      gap ≤ circleNorm (((ps.length + 1).factorial : ℝ) * P.coeff (ps.length + 1) *
        ∏ i, (h i : ℝ)) := by rw [hlen]; exact hsep
  have hnonneg : 0 ≤ 1 / (2 * (L : ℝ) * gap) := by positivity
  have hp (t : DrawSamples B ps.length) :
      (intervalMean A L (drawCube t (fun y => e (P.eval (y : ℝ))))).re ≤
        (if drawHasZero t then 1 else 0) + 1 / (2 * L * gap) := by
    apply (Complex.re_le_norm _).trans
    by_cases ht : drawHasZero t
    · rw [if_pos ht]
      exact (norm_intervalMean_le A L _ (norm_drawCube_le t _ (fun y => by simp))).trans
        (by linarith)
    · rw [if_neg ht, zero_add]
      exact norm_polynomialCubeMean_le t P hpn A hL gap hgap hsn ht
  have hm := (drawProductLaw ps).real_mono hp
  rw [FiniteLaw.real_add, FiniteLaw.real_const] at hm
  have hz := uniform_zero_probability_le hB a
  unfold drawnCubeMean
  rw [FiniteLaw.complex_re]
  exact hm.trans (add_le_add hz le_rfl)

/-- Paper: a:weyl. Interval Weyl bound with the explicit constant `6(2^(k-1)-1)` in the boundary
error. -/
theorem interval_weyl {k B L : ℕ} (hk : 2 ≤ k) (hB : 0 < B) (hL : 0 < L)
    (P : ℝ[X]) (hP : P.natDegree ≤ k) (A : ℤ)
    (gap : ℝ) (hgap : 0 < gap)
    (hsep : ∀ h : Fin (k - 1) → ℕ, (∀ i, 1 ≤ h i ∧ h i ≤ B) →
      gap ≤ circleNorm ((k.factorial : ℝ) * P.coeff k * ∏ i, (h i : ℝ))) :
    ‖intervalMean A L (fun y => e (P.eval (y : ℝ)))‖ ^ (2 ^ (k - 1)) ≤
      (k - 1 : ℕ) / (B : ℝ) + vdError (k - 1) B L + 1 / (2 * L * gap) := by
  letI : NeZero B := ⟨hB.ne'⟩
  let p := FiniteLaw.uniform (Fin B)
  have ha : k - 1 = k - 2 + 1 := by omega
  have hlist : p :: List.replicate (k - 2) p = List.replicate (k - 1) p := by
    rw [ha, List.replicate_succ]
  have hv := interval_vanDerCorput p (List.replicate (k - 2) p) A hL
    (fun y => e (P.eval (y : ℝ))) (fun y => by simp)
  rw [hlist, List.length_replicate] at hv
  have hd : P.natDegree ≤ (k - 1) + 1 := by omega
  have hs : ∀ h : Fin (k - 1) → ℕ, (∀ i, 1 ≤ h i ∧ h i ≤ B) →
      gap ≤ circleNorm ((((k - 1) + 1).factorial : ℝ) * P.coeff ((k - 1) + 1) *
        ∏ i, (h i : ℝ)) := by simpa only [show k - 1 + 1 = k by omega] using hsep
  have hm := polynomial_drawnCubeMean_le hB P hd A hL gap hgap hs
  linarith

end GelfondSarnak
