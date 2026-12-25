import Mathlib.Analysis.Complex.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.Positivity

/-!
# Exact finite output probability laws

Probability laws are finite real tables with proved nonnegative entries
and total mass one. Complex expectations are finite sums, so this layer
does not require a separate measure-theoretic representation theorem.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

open scoped BigOperators

/-- A probability law on a finite output alphabet. -/
structure OutputLaw (A : Type*) [Fintype A] where
  mass : A → ℝ
  nonnegative : ∀ a : A, 0 ≤ mass a
  total_mass : ∑ a : A, mass a = 1

namespace OutputLaw

noncomputable section
open Classical

variable {A : Type*} [Fintype A]

/-- Every coordinate of a finite probability law lies below one. -/
theorem mass_le_one (ν : OutputLaw A) (a : A) : ν.mass a ≤ 1 := by
  rw [← ν.total_mass]
  exact Finset.single_le_sum (fun b _ => ν.nonnegative b) (Finset.mem_univ a)

/-- Complex expectation against the exact finite law. -/
def expectation (ν : OutputLaw A) (f : A → ℂ) : ℂ :=
  ∑ a : A, (ν.mass a : ℂ) * f a

/-- The point mass at a finite output symbol. -/
def pointMass (a : A) : OutputLaw A where
  mass b := if a = b then 1 else 0
  nonnegative b := by split_ifs <;> norm_num
  total_mass := by simp

@[simp] theorem pointMass_expectation (a : A) (f : A → ℂ) :
    (pointMass a).expectation f = f a := by
  simp only [expectation, pointMass, apply_ite, Complex.ofReal_one, Complex.ofReal_zero]
  simp

/-- The image of the uniform law on an actual nonempty finite set. -/
def uniformImage {T : Type*} [Fintype T] [Nonempty T] (f : T → A) : OutputLaw A where
  mass a := (∑ t : T, if f t = a then 1 else 0) / (Fintype.card T : ℝ)
  nonnegative a := by positivity
  total_mass := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [Fintype.card_ne_zero]

/-- Paper: b:aut-law. Integration against a finite image law is
exactly the uniform average over the underlying finite sample set. -/
theorem uniformImage_expectation {T : Type*} [Fintype T] [Nonempty T]
    (f : T → A) (o : A → ℂ) :
    (uniformImage f).expectation o =
      (∑ t : T, o (f t)) / (Fintype.card T : ℂ) := by
  simp only [expectation, uniformImage]
  simp only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast,
    apply_ite, Complex.ofReal_one, Complex.ofReal_zero]
  simp only [div_mul_eq_mul_div, div_eq_mul_inv, ← Finset.sum_mul]
  congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  simp [mul_comm]

/-- Each probability coordinate is the expectation of its indicator. -/
theorem mass_eq_indicator_expectation (ν : OutputLaw A) (a : A) :
    (ν.mass a : ℂ) = ν.expectation (fun b => if b = a then 1 else 0) := by
  simp [expectation]

@[ext] theorem ext {ν μ : OutputLaw A} (h : ∀ a : A, ν.mass a = μ.mass a) : ν = μ := by
  cases ν
  cases μ
  congr
  exact funext h

end
end OutputLaw
end GelfondSarnak.Automata
