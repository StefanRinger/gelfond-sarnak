import GelfondSarnak.Automata.FiniteLaw
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The actual finite product law in the normality argument

All probabilities are finite sums of the original output masses. The
product law is constructed, with no independence or moment assumption.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata.OutputLaw

noncomputable section
open Classical
open scoped BigOperators

variable {A J : Type*} [Fintype A] [Fintype J]

/-- Real expectation against the original finite table. -/
def realExpectation (law : OutputLaw A) (f : A → ℝ) : ℝ :=
  ∑ a, law.mass a * f a

/-- The finite event probability against the original table. -/
def eventProbability (law : OutputLaw A) (event : Finset A) : ℝ :=
  ∑ a ∈ event, law.mass a

/-- The actual independent product of the prescribed one-letter laws. -/
def product (laws : J → OutputLaw A) : OutputLaw (J → A) where
  mass word := ∏ j, (laws j).mass (word j)
  nonnegative word := Finset.prod_nonneg (fun j _ => (laws j).nonnegative (word j))
  total_mass := by
    rw [← Fintype.prod_sum]
    simp only [OutputLaw.total_mass, Finset.prod_const_one]

/-- Paper: b:automatic-normality. Product expectations factor
exactly into the original one-letter expectations. -/
theorem product_realExpectation_prod (laws : J → OutputLaw A) (f : J → A → ℝ) :
    (product laws).realExpectation (fun word => ∏ j, f j (word j)) =
      ∏ j, (laws j).realExpectation (f j) := by
  simp only [realExpectation, product, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun j a => (laws j).mass a * f j a)).symm

/-- Paper: b:automatic-normality. Product exponential moments
factor without an independence premise. -/
theorem product_realExpectation_exp_sum (laws : J → OutputLaw A) (f : J → A → ℝ) :
    (product laws).realExpectation (fun word => Real.exp (∑ j, f j (word j))) =
      ∏ j, (laws j).realExpectation (fun a => Real.exp (f j a)) := by
  simp_rw [Real.exp_sum]
  exact product_realExpectation_prod laws (fun j a => Real.exp (f j a))

/-- Paper: b:automatic-normality. Finite event probabilities are
nonnegative and at most one. -/
theorem eventProbability_bounds (law : OutputLaw A) (event : Finset A) :
    0 ≤ law.eventProbability event ∧ law.eventProbability event ≤ 1 := by
  refine ⟨Finset.sum_nonneg (fun a _ => law.nonnegative a), ?_⟩
  rw [← law.total_mass]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun a _ _ => law.nonnegative a)

/-- Paper: b:automatic-normality. Event inclusion increases the
actual finite probability. -/
theorem eventProbability_mono (law : OutputLaw A) {first second : Finset A}
    (h : first ⊆ second) : law.eventProbability first ≤ law.eventProbability second := by
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun a _ _ => law.nonnegative a)

/-- Paper: b:automatic-normality. Exponential Markov for the
actual finite table, before choosing any family of biased positions. -/
theorem eventProbability_le_exp_moment (law : OutputLaw A) (f : A → ℝ)
    (event : Finset A) (threshold : ℝ) (h : ∀ a ∈ event, threshold ≤ f a) :
    law.eventProbability event ≤ Real.exp (-threshold) *
      law.realExpectation (fun a => Real.exp (f a)) := by
  have hsum : Real.exp threshold * law.eventProbability event ≤
      law.realExpectation (fun a => Real.exp (f a)) := by
    rw [eventProbability, Finset.mul_sum]
    calc
      _ ≤ ∑ a ∈ event, law.mass a * Real.exp (f a) := by
        apply Finset.sum_le_sum
        intro a ha
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (h a ha)) (law.nonnegative a)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun a _ _ => mul_nonneg (law.nonnegative a) (Real.exp_pos _).le)
  have hmul := mul_le_mul_of_nonneg_left hsum (Real.exp_pos (-threshold)).le
  simpa only [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] using hmul

/-- Paper: b:automatic-normality. A centered variable bounded by
one has the finite exponential-moment estimate used for word bias. -/
theorem realExpectation_exp_centered_le (law : OutputLaw A) (f : A → ℝ)
    (hbound : ∀ a, |f a| ≤ 1) (hcenter : law.realExpectation f = 0)
    (t : ℝ) (ht : |t| ≤ 1) :
    law.realExpectation (fun a => Real.exp (t * f a)) ≤ Real.exp (t ^ 2) := by
  have hpoint (a : A) : Real.exp (t * f a) ≤ 1 + t * f a + t ^ 2 := by
    have habs : |t * f a| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul ht (hbound a) (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have hrem := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le habs)).2
    have hf : (f a) ^ 2 ≤ 1 := by nlinarith [abs_le.mp (hbound a)]
    have hsq : (t * f a) ^ 2 ≤ t ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hf (sq_nonneg t)]
    linarith
  calc
    _ ≤ law.realExpectation (fun a => 1 + t * f a + t ^ 2) :=
      Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hpoint a) (law.nonnegative a))
    _ = 1 + t ^ 2 := by
      simp only [realExpectation, mul_add, mul_one, Finset.sum_add_distrib]
      rw [law.total_mass]
      have hfirst : (∑ a, law.mass a * (t * f a)) = t * law.realExpectation f := by
        rw [realExpectation, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a ha
        ring
      rw [hfirst, hcenter, mul_zero, add_zero, ← Finset.sum_mul, law.total_mass, one_mul]
    _ ≤ _ := by linarith [Real.add_one_le_exp (t ^ 2)]

/-- Paper: b:automatic-normality. The centered indicator of an
actual output letter has zero expectation. -/
theorem centered_indicator_mean (law : OutputLaw A) (letter : A) :
    law.realExpectation (fun a => (if a = letter then 1 else 0) - law.mass letter) = 0 := by
  simp only [realExpectation, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq', ← Finset.sum_mul, law.total_mass, one_mul]
  simp

/-- Paper: b:automatic-normality. The centered indicator of an
actual output letter is bounded by one at every letter. -/
theorem centered_indicator_abs_le_one (law : OutputLaw A) (letter a : A) :
    |(if a = letter then 1 else 0) - law.mass letter| ≤ 1 := by
  have hlo := law.nonnegative letter
  have hhi := law.mass_le_one letter
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

end
end GelfondSarnak.Automata.OutputLaw
