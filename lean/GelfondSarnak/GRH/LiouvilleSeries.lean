import GelfondSarnak.Arithmetic.Convolution
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-!
# The character-twisted Liouville Dirichlet series

The identity follows from the actual square-indicator convolution proved in
L1. It is unconditional in the half-plane of absolute convergence and hence
does not introduce an additional analytic input for the GRH argument.
-/

set_option autoImplicit false

namespace GelfondSarnak.GRH

open scoped BigOperators LSeries.notation

/-- Liouville's function as a complex sequence, with its usual value zero at zero. -/
noncomputable def liouvilleSequence (n : ℕ) : ℂ := (ArithmeticFunction.liouville n : ℂ)

/-- The positive-square indicator used in the exact Liouville convolution. -/
noncomputable def positiveSquareSequence (n : ℕ) : ℂ := (Arithmetic.squareIndicator n : ℂ)

/-- Paper: a:grh-progression. The complex Liouville sequence has modulus
at most one at every integer, including zero. -/
theorem liouvilleSequence_norm_le (n : ℕ) : ‖liouvilleSequence n‖ ≤ 1 :=
  Arithmetic.norm_liouville_le_one n

/-- Paper: a:grh-progression. The square-indicator identity is preserved
by the coefficient embedding from the integers to the complex numbers. -/
theorem complex_zeta_liouville_convolution :
    (ArithmeticFunction.zeta : ArithmeticFunction ℂ) *
      (ArithmeticFunction.liouville : ArithmeticFunction ℂ) =
        (Arithmetic.squareIndicator : ArithmeticFunction ℂ) := by
  rw [← ArithmeticFunction.coe_coe, ← ArithmeticFunction.intCoe_mul,
    Arithmetic.zeta_convolve_liouville]

/-- Paper: a:grh-progression. Dirichlet convolution by the constant-one
sequence is exactly the positive-square indicator for Liouville's function. -/
theorem one_convolution_liouville :
    (1 : ℕ → ℂ) ⍟ liouvilleSequence = positiveSquareSequence := by
  rw [LSeries.one_convolution_eq_zeta_convolution]
  change ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) : ℕ → ℂ) ⍟
    ((ArithmeticFunction.liouville : ArithmeticFunction ℂ) : ℕ → ℂ) =
      ((Arithmetic.squareIndicator : ArithmeticFunction ℂ) : ℕ → ℂ)
  rw [ArithmeticFunction.coe_mul, complex_zeta_liouville_convolution]

/-- Paper: a:grh-progression. Twisting the exact convolution by any
Dirichlet character gives the corresponding twisted positive-square sequence. -/
theorem character_convolution_liouville {N : ℕ} (χ : DirichletCharacter ℂ N) :
    ((χ ·) : ℕ → ℂ) ⍟ (((χ ·) : ℕ → ℂ) * liouvilleSequence) =
      ((χ ·) : ℕ → ℂ) * positiveSquareSequence := by
  simpa only [mul_one, one_convolution_liouville] using
    χ.mul_convolution_distrib (1 : ℕ → ℂ) liouvilleSequence

/-- Paper: a:grh-progression. Squaring a natural number is an injective
index change, including the zero term excluded from every Dirichlet series. -/
theorem nat_square_injective : Function.Injective (fun n : ℕ => n ^ 2) := by
  intro m n h
  nlinarith

/-- Paper: a:grh-progression. The positive-square Dirichlet series is the
ordinary series of the squared character at twice the argument. -/
theorem character_square_LSeries {N : ℕ} (χ : DirichletCharacter ℂ N) (s : ℂ) :
    LSeries (((χ ·) : ℕ → ℂ) * positiveSquareSequence) s =
      LSeries (((χ ^ 2) ·) : ℕ → ℂ) (2 * s) := by
  classical
  let f : ℕ → ℂ := LSeries.term (((χ ·) : ℕ → ℂ) * positiveSquareSequence) s
  have hsupport : Function.support f ⊆ Set.range (fun n : ℕ => n ^ 2) := by
    intro n hn
    by_contra hnot
    have hnonsquare : ¬ IsSquare n := by
      rintro ⟨k, rfl⟩
      exact hnot ⟨k, by simp only [pow_two]⟩
    apply hn
    simp [f, LSeries.term, positiveSquareSequence, Arithmetic.squareIndicator, hnonsquare]
  have hreindex := nat_square_injective.tsum_eq hsupport
  change (∑' n, f n) = _
  rw [← hreindex]
  unfold LSeries
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · simp [hn, f]
  · have hsquare : IsSquare (n ^ 2) := ⟨n, by simp only [pow_two]⟩
    dsimp only [f]
    rw [LSeries.term_of_ne_zero (pow_ne_zero 2 hn), LSeries.term_of_ne_zero hn]
    simp only [Pi.mul_apply, positiveSquareSequence, Arithmetic.squareIndicator,
      pow_ne_zero 2 hn, ↓reduceIte, hsquare, Int.cast_one, mul_one,
      Nat.cast_pow, map_pow]
    rw [← Complex.natCast_cpow_natCast_mul]
    simp [hn, hsquare, χ.pow_apply' (by decide : (2 : ℕ) ≠ 0)]

/-- Paper: a:grh-progression. The twisted Liouville series converges
absolutely in the same initial half-plane as the Dirichlet L-series. -/
theorem liouville_LSeriesSummable {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable liouvilleSequence s :=
  LSeriesSummable_of_bounded_of_one_lt_re
    (fun n _ => liouvilleSequence_norm_le n) hs

/-- Paper: a:grh-progression. Exact product identity for the actual
absolutely convergent Liouville series twisted by a Dirichlet character. -/
theorem character_LSeries_mul_liouville {N : ℕ} (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries ((χ ·) : ℕ → ℂ) s *
      LSeries (((χ ·) : ℕ → ℂ) * liouvilleSequence) s =
        LSeries (((χ ^ 2) ·) : ℕ → ℂ) (2 * s) := by
  rw [← LSeries_convolution' (χ.LSeriesSummable_of_one_lt_re hs)
    (χ.LSeriesSummable_mul (liouville_LSeriesSummable hs)),
    character_convolution_liouville, character_square_LSeries]

/-- Paper: a:grh-progression. The Liouville Dirichlet series equals the
quotient used in the contour argument; this initial identity needs no GRH. -/
theorem character_liouville_LSeries_eq_ratio {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    LSeries (((χ ·) : ℕ → ℂ) * liouvilleSequence) s =
      (χ ^ 2).LFunction (2 * s) / χ.LFunction s := by
  have h2s : 1 < (2 * s).re := by
    norm_num [Complex.mul_re]
    linarith
  rw [(χ ^ 2).LFunction_eq_LSeries h2s, χ.LFunction_eq_LSeries hs]
  apply (eq_div_iff (χ.LSeries_ne_zero_of_one_lt_re hs)).2
  simpa only [mul_comm] using character_LSeries_mul_liouville χ hs

end GelfondSarnak.GRH
