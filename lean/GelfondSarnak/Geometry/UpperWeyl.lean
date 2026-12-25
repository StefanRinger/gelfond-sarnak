module

public import GelfondSarnak.Differencing.Weyl
public import GelfondSarnak.Drawing.FiniteLawMeasure
public import GelfondSarnak.Recurrence.IntegerCharacters

@[expose] public section

/-! # Uniform Weyl and small-arc bounds for the upper mixed tests -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.TestGeometry

open Polynomial
open scoped BigOperators

/-- Paper: b:mb-upper. No reduction modulo one occurs inside the central half interval. -/
theorem circleNorm_eq_abs_of_abs_le_half {x : ℝ} (hx : |x| ≤ 1 / 2) : circleNorm x = |x| := by
  apply (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).2
  simpa only [abs_one] using hx

/-- Paper: b:mb-upper. A moderate nonzero leading coefficient supplies every final Weyl separation
test. -/
theorem leading_multipliers_separated {s B : ℕ} (hs : 2 ≤ s) (hB : 0 < B)
    {a gap : ℝ} (hgap : 0 < gap) (hlower : gap ≤ |a|)
    (hupper : (s.factorial : ℝ) * (B : ℝ) ^ (s - 1) * |a| ≤ 1 / 2)
    (h : Fin (s - 1) → ℕ) (hh : ∀ i, 1 ≤ h i ∧ h i ≤ B) :
    gap ≤ circleNorm ((s.factorial : ℝ) * a * ∏ i, (h i : ℝ)) := by
  have hprod0 : 0 ≤ ∏ i, (h i : ℝ) := Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hprod1 : (1 : ℝ) ≤ ∏ i, (h i : ℝ) :=
    Finset.one_le_prod₀ (fun i _ => by exact_mod_cast (hh i).1)
  have hprodB : (∏ i, (h i : ℝ)) ≤ (B : ℝ) ^ (s - 1) := by
    calc
      (∏ i, (h i : ℝ)) ≤ ∏ _i : Fin (s - 1), (B : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => by exact_mod_cast (hh i).2)
      _ = _ := by simp
  have hfac1 : (1 : ℝ) ≤ s.factorial := by exact_mod_cast Nat.factorial_pos s
  have habs : |(s.factorial : ℝ) * a * ∏ i, (h i : ℝ)| =
      (s.factorial : ℝ) * |a| * ∏ i, (h i : ℝ) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hprod0]
  have hsmall : |(s.factorial : ℝ) * a * ∏ i, (h i : ℝ)| ≤ 1 / 2 := by
    rw [habs]
    have h := mul_le_mul_of_nonneg_left hprodB (mul_nonneg (Nat.cast_nonneg s.factorial) (abs_nonneg a))
    nlinarith only [h, hupper]
  rw [circleNorm_eq_abs_of_abs_le_half hsmall, habs]
  have hm : (1 : ℝ) ≤ (s.factorial : ℝ) * ∏ i, (h i : ℝ) := by nlinarith
  have h := mul_le_mul_of_nonneg_right hm (abs_nonneg a)
  nlinarith only [h, hlower]

/-- Paper: b:mb-upper. The explicit Weyl bound needs only upper and lower bounds on the leading
coefficient. -/
theorem interval_weyl_of_leading_bounds {s B L : ℕ} (hs : 2 ≤ s) (hB : 0 < B) (hL : 0 < L)
    (P : ℝ[X]) (hP : P.natDegree ≤ s) (A : ℤ) {gap : ℝ} (hgap : 0 < gap)
    (hlower : gap ≤ |P.coeff s|)
    (hupper : (s.factorial : ℝ) * (B : ℝ) ^ (s - 1) * |P.coeff s| ≤ 1 / 2) :
    ‖intervalMean A L (fun y => e (P.eval (y : ℝ)))‖ ^ (2 ^ (s - 1)) ≤
      (s - 1 : ℕ) / (B : ℝ) + vdError (s - 1) B L + 1 / (2 * L * gap) := by
  exact interval_weyl hs hB hL P hP A gap hgap
    (leading_multipliers_separated hs hB hgap hlower hupper)

/-- Paper: b:mb-upper. All nonzero Fourier frequencies of a moderate monomial share one
origin-independent Weyl bound. -/
theorem interval_monomial_weyl {s B L : ℕ} (hs : 2 ≤ s) (hB : 0 < B) (hL : 0 < L)
    (A : ℤ) (c : ℝ) {a gap upper F : ℝ} (hgap : 0 < gap)
    (hlower : gap ≤ |a|) (hupper : |a| ≤ upper)
    (hbudget : (s.factorial : ℝ) * F * (B : ℝ) ^ (s - 1) * upper ≤ 1 / 2)
    {n : ℤ} (hn : n ≠ 0) (hnF : |(n : ℝ)| ≤ F) :
    ‖intervalMean A L (fun y => e ((n : ℝ) * (a * (y : ℝ) ^ s + c)))‖ ^ (2 ^ (s - 1)) ≤
      (s - 1 : ℕ) / (B : ℝ) + vdError (s - 1) B L + 1 / (2 * L * gap) := by
  let P : ℝ[X] := C ((n : ℝ) * a) * X ^ s + C ((n : ℝ) * c)
  have hs0 : s ≠ 0 := by omega
  have hdeg : P.natDegree ≤ s := by
    apply natDegree_le_iff_coeff_eq_zero.2
    intro j hj
    dsimp only [P]
    rw [coeff_add, coeff_C_mul, coeff_X_pow]
    simp only [show j ≠ s by omega, show s ≠ j by omega, ite_false, mul_zero,
      coeff_C, show j ≠ 0 by omega, zero_add]
  have hcoeff : P.coeff s = (n : ℝ) * a := by
    dsimp only [P]
    rw [coeff_add, coeff_C_mul, coeff_X_pow]
    simp only [ite_true, mul_one, coeff_C, hs0, ite_false, add_zero]
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    have h : (1 : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hn
    simpa only [Nat.cast_natAbs, Int.cast_abs] using h
  have hF0 : 0 ≤ F := (abs_nonneg _).trans hnF
  have hu0 : 0 ≤ upper := (abs_nonneg _).trans hupper
  have hlo : gap ≤ |P.coeff s| := by
    rw [hcoeff, abs_mul]
    nlinarith [abs_nonneg a]
  have hup : (s.factorial : ℝ) * (B : ℝ) ^ (s - 1) * |P.coeff s| ≤ 1 / 2 := by
    rw [hcoeff, abs_mul]
    have hmul := mul_le_mul hnF hupper (abs_nonneg a) hF0
    have h := mul_le_mul_of_nonneg_left hmul
      (mul_nonneg (Nat.cast_nonneg s.factorial) (pow_nonneg (Nat.cast_nonneg B) (s - 1)))
    nlinarith only [h, hbudget]
  have h := interval_weyl_of_leading_bounds hs hB hL P hdeg A hgap hlo hup
  have heval (y : ℤ) : P.eval (y : ℝ) = (n : ℝ) * (a * (y : ℝ) ^ s + c) := by
    simp only [P, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    ring
  simpa only [heval] using h

/-- Paper: b:mb-upper. An explicit positive target error converts the powered Weyl bound into a
Fourier-mean bound. -/
theorem interval_monomial_weyl_le {s B L : ℕ} (hs : 2 ≤ s) (hB : 0 < B) (hL : 0 < L)
    (A : ℤ) (c : ℝ) {a gap upper F E : ℝ} (hgap : 0 < gap) (hE : 0 ≤ E)
    (hlower : gap ≤ |a|) (hupper : |a| ≤ upper)
    (hbudget : (s.factorial : ℝ) * F * (B : ℝ) ^ (s - 1) * upper ≤ 1 / 2)
    (herror : (s - 1 : ℕ) / (B : ℝ) + vdError (s - 1) B L + 1 / (2 * L * gap) ≤
      E ^ (2 ^ (s - 1)))
    {n : ℤ} (hn : n ≠ 0) (hnF : |(n : ℝ)| ≤ F) :
    ‖intervalMean A L (fun y => e ((n : ℝ) * (a * (y : ℝ) ^ s + c)))‖ ≤ E := by
  have h := (interval_monomial_weyl hs hB hL A c hgap hlower hupper hbudget hn hnF).trans herror
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hE (by positivity)).mp h

end GelfondSarnak.TestGeometry
