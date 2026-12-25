module

public import GelfondSarnak.Drawing.Upper.Statement
public import GelfondSarnak.Geometry.UpperWeyl

@[expose] public section

/-! # Polynomial images of the actual upper-window drawing laws -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Drawing

open Polynomial Classical
open scoped BigOperators

/-- Paper: b:sp-inherit. Integer nonresonance controls every frequency and every nonzero Weyl
multiplier without changing the leading coefficient. -/
theorem leading_nonresonant_multipliers {s H : ℕ} {frequency : ℤ} {leading gap cutoff bound : ℝ}
    (hfrequency : frequency ≠ 0) (hfrequencyBound : |(frequency : ℝ)| ≤ cutoff)
    (hbudget : (s.factorial : ℝ) * cutoff * (H : ℝ) ^ (s - 1) ≤ bound)
    (hsep : ∀ k : ℤ, 1 ≤ |(k : ℝ)| → |(k : ℝ)| ≤ bound → gap ≤ circleNorm ((k : ℝ) * leading))
    (steps : Fin (s - 1) → ℕ) (hsteps : ∀ i, 1 ≤ steps i ∧ steps i ≤ H) :
    gap ≤ circleNorm ((s.factorial : ℝ) * ((frequency : ℝ) * leading) * ∏ i, (steps i : ℝ)) := by
  let k : ℤ := (s.factorial : ℤ) * frequency * ∏ i, (steps i : ℤ)
  have hkne : k ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero (by exact_mod_cast (Nat.factorial_ne_zero s)) hfrequency)
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => by exact_mod_cast (show steps i ≠ 0 by have := (hsteps i).1; omega))
  have hkone : 1 ≤ |(k : ℝ)| := by
    have hi : (1 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast (Int.natAbs_pos.mpr hkne)
    simpa only [Nat.cast_natAbs, Int.cast_abs] using hi
  have hprod : (∏ i, (steps i : ℝ)) ≤ (H : ℝ) ^ (s - 1) := by
    calc
      _ ≤ ∏ _i : Fin (s - 1), (H : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => by exact_mod_cast (hsteps i).2)
      _ = _ := by simp
  have hkabs : |(k : ℝ)| = (s.factorial : ℝ) * |(frequency : ℝ)| * ∏ i, (steps i : ℝ) := by
    simp only [k, Int.cast_mul, Int.cast_natCast, Int.cast_prod, abs_mul,
      Finset.abs_prod, Nat.abs_cast]
  have hkupper : |(k : ℝ)| ≤ bound := by
    rw [hkabs]
    apply le_trans _ hbudget
    apply mul_le_mul (mul_le_mul_of_nonneg_left hfrequencyBound (Nat.cast_nonneg s.factorial)) hprod
    · exact Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)
    · exact mul_nonneg (Nat.cast_nonneg _) ((abs_nonneg _).trans hfrequencyBound)
  have hh := hsep k hkone hkupper
  convert hh using 1
  congr 1
  simp only [k, Int.cast_mul, Int.cast_natCast, Int.cast_prod]
  ring

/-- Paper: b:sp-upperdraw, b:sp-inherit. Every linear twist of a polynomial sample has the same Weyl
bound, uniformly in all lower coefficients. -/
theorem polynomial_linearPeak_le {s B H : ℕ} (hs : 2 ≤ s) (hB : 0 < B) (hH : 0 < H)
    (P : ℝ[X]) (hP : P.natDegree ≤ s) {frequency : ℤ} (hfrequency : frequency ≠ 0)
    {gap cutoff bound E : ℝ} (hgap : 0 < gap) (hE : 0 ≤ E)
    (hfrequencyBound : |(frequency : ℝ)| ≤ cutoff)
    (hbudget : (s.factorial : ℝ) * cutoff * (H : ℝ) ^ (s - 1) ≤ bound)
    (hsep : ∀ k : ℤ, 1 ≤ |(k : ℝ)| → |(k : ℝ)| ≤ bound → gap ≤ circleNorm ((k : ℝ) * P.coeff s))
    (herror : (s - 1 : ℕ) / (H : ℝ) + vdError (s - 1) H B + 1 / (2 * B * gap) ≤ E ^ (2 ^ (s - 1))) :
    linearPeak (fun p : Fin B => e ((frequency : ℝ) * P.eval (p.val : ℝ))) ≤ E := by
  apply ciSup_le
  intro xi
  let R : ℝ[X] := C (frequency : ℝ) * P + C xi * X
  have hRdegree : R.natDegree ≤ s := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    simp only [R, coeff_add, coeff_C_mul, coeff_X, coeff_eq_zero_of_natDegree_lt (hP.trans_lt hj),
      mul_zero, show 1 ≠ j by omega, ite_false, add_zero]
  have hRcoeff : R.coeff s = (frequency : ℝ) * P.coeff s := by
    simp only [R, coeff_add, coeff_C_mul, coeff_X, show 1 ≠ s by omega, ite_false, mul_zero, add_zero]
  have hw := interval_weyl hs hH hB R hRdegree 0 gap hgap
    (fun steps hsteps => by
      rw [hRcoeff]
      exact leading_nonresonant_multipliers hfrequency hfrequencyBound hbudget hsep steps hsteps)
  have heq : linearSampleMean (fun p : Fin B => e ((frequency : ℝ) * P.eval (p.val : ℝ))) xi =
      intervalMean 0 B (fun y => e (R.eval (y : ℝ))) := by
    simp only [linearSampleMean, sampleMean, intervalMean, intervalSum, Finset.sum_range,
      zero_add, Int.cast_natCast, R, eval_add, eval_mul, eval_C, eval_X, e_add]
  rw [heq]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hE (by positivity)).mp (hw.trans herror)

/-- Paper: b:sp-upperdraw, b:sp-inherit. The original upper law transfers the twist-uniform
polynomial bound with precisely its proved normalization loss. -/
theorem upper_law_polynomial_mode {s B H : ℕ} (hs : 2 ≤ s) (hB : 0 < B) (hH : 0 < H)
    (law : FiniteLaw (Fin B)) {loss : ℝ} (hloss : 0 ≤ loss)
    (hdom : ∀ f : Fin B → ℂ, ‖law.complex f‖ ≤ loss * linearPeak f)
    (P : ℝ[X]) (hP : P.natDegree ≤ s) {frequency : ℤ} (hfrequency : frequency ≠ 0)
    {gap cutoff bound E : ℝ} (hgap : 0 < gap) (hE : 0 ≤ E)
    (hfrequencyBound : |(frequency : ℝ)| ≤ cutoff)
    (hbudget : (s.factorial : ℝ) * cutoff * (H : ℝ) ^ (s - 1) ≤ bound)
    (hsep : ∀ k : ℤ, 1 ≤ |(k : ℝ)| → |(k : ℝ)| ≤ bound → gap ≤ circleNorm ((k : ℝ) * P.coeff s))
    (herror : (s - 1 : ℕ) / (H : ℝ) + vdError (s - 1) H B + 1 / (2 * B * gap) ≤ E ^ (2 ^ (s - 1))) :
    ‖law.complex (fun p => e ((frequency : ℝ) * P.eval (p.val : ℝ)))‖ ≤ loss * E :=
  (hdom _).trans (mul_le_mul_of_nonneg_left
    (polynomial_linearPeak_le hs hB hH P hP hfrequency hgap hE hfrequencyBound hbudget hsep herror) hloss)

/-- Paper: b:sp-upperdraw, b:sp-inherit. Every arc image of an actual upper draw has the explicit
inherited polynomial discrepancy. -/
theorem upper_law_polynomial_discrepancy {s B H J : ℕ} (hs : 2 ≤ s)
    (hB : 0 < B) (hH : 0 < H) (hJ : 0 < J)
    (law : FiniteLaw (Fin B)) {loss : ℝ} (hloss : 0 ≤ loss)
    (hdom : ∀ f : Fin B → ℂ, ‖law.complex f‖ ≤ loss * linearPeak f)
    (P : ℝ[X]) (hP : P.natDegree ≤ s) (arc : ArcSet)
    {gap bound E : ℝ} (hgap : 0 < gap) (hE : 0 ≤ E)
    (hbudget : (s.factorial : ℝ) * (J : ℝ) * (H : ℝ) ^ (s - 1) ≤ bound)
    (hsep : ∀ k : ℤ, 1 ≤ |(k : ℝ)| → |(k : ℝ)| ≤ bound → gap ≤ circleNorm ((k : ℝ) * P.coeff s))
    (herror : (s - 1 : ℕ) / (H : ℝ) + vdError (s - 1) H B + 1 / (2 * B * gap) ≤ E ^ (2 ^ (s - 1))) :
    |law.real (fun p => if ((P.eval (p.val : ℝ) : ℝ) : UnitAddCircle) ∈ arc.carrier then 1 else 0) - arc.length| ≤
      2 / Real.sqrt J + (J : ℝ) * (loss * E) := by
  apply finiteLaw_arc_discrepancy law (fun p => ((P.eval (p.val : ℝ) : ℝ) : UnitAddCircle)) hJ arc (mul_nonneg hloss hE)
  intro frequency hfrequency hfrequencyBound
  simp only [fourier_real_argument]
  apply upper_law_polynomial_mode hs hB hH law hloss hdom P hP hfrequency hgap hE
    (by exact_mod_cast hfrequencyBound.le) hbudget hsep herror

end GelfondSarnak.Drawing
