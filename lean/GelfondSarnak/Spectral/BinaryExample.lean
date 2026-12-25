import GelfondSarnak.Spectral.Substitution
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open Polynomial
open scoped Matrix

/-- Paper: e:binary, the example `a ↦ abbb`, `b ↦ a`. The letters `a` and `b` are
respectively `0` and `1`. -/
def binaryExample : Substitution (Fin 2) := ![[0, 1, 1, 1], [0]]

/-- Paper: e:binary, the actual count-row matrix of the example. -/
theorem binaryExample_incidence :
    incidenceMatrix binaryExample = !![1, 3; 1, 0] := by
  decide

/-- Paper: e:binary, an exact positive-power certificate for the example. -/
theorem binaryExample_incidence_square :
    incidenceMatrix binaryExample ^ 2 = !![4, 3; 1, 3] := by
  rw [binaryExample_incidence]
  decide

/-- Paper: e:binary, the example substitution is primitive. -/
theorem binaryExample_primitive : IsPrimitive binaryExample := by
  refine ⟨2, by decide, ?_⟩
  rw [binaryExample_incidence_square]
  intro i j
  fin_cases i <;> fin_cases j <;> decide

/-- Paper: e:binary, the incidence matrix viewed over a commutative ring. -/
def binaryExampleMatrix (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  !![1, 3; 1, 0]

/-- Paper: e:binary, the characteristic polynomial of the example. -/
theorem binaryExample_charpoly (R : Type*) [CommRing R] :
    (binaryExampleMatrix R).charpoly = X ^ 2 - X - 3 := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp [binaryExampleMatrix, Matrix.charmatrix_apply, Polynomial.C_ofNat]
  ring

/-- Paper: e:binary. Characteristic polynomial of the scalar extension of
the actual word-count matrix to the integers. -/
theorem binaryExample_actual_charpoly :
    ((incidenceMatrix binaryExample).map (fun n : ℕ => (n : ℤ))).charpoly =
      (X ^ 2 - X - 3 : ℤ[X]) := by
  have hcast : (incidenceMatrix binaryExample).map (fun n : ℕ => (n : ℤ)) =
      binaryExampleMatrix ℤ := by
    rw [binaryExample_incidence]
    decide
  rw [hcast, binaryExample_charpoly]

/-- Paper: e:binary, the positive dominant real root in the example. -/
def binaryExamplePerron : ℝ := (1 + Real.sqrt 13) / 2

/-- Paper: e:binary, its other real algebraic conjugate. -/
def binaryExampleConjugate : ℝ := (1 - Real.sqrt 13) / 2

/-- Paper: e:binary, exact arithmetic for the quadratic radical. -/
theorem binaryExample_sqrt_sq : (Real.sqrt 13) ^ 2 = 13 := by
  exact Real.sq_sqrt (by norm_num)

/-- Paper: e:binary, both roots satisfy the claimed characteristic polynomial. -/
theorem binaryExample_roots :
    binaryExamplePerron ^ 2 - binaryExamplePerron - 3 = 0 ∧
      binaryExampleConjugate ^ 2 - binaryExampleConjugate - 3 = 0 := by
  dsimp [binaryExamplePerron, binaryExampleConjugate]
  constructor <;> nlinarith [binaryExample_sqrt_sq]

/-- Paper: e:binary, an exact strict lower bound on the positive root. -/
theorem binaryExample_perron_gt_two : 2 < binaryExamplePerron := by
  have hs : 3 < Real.sqrt 13 := by
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  dsimp [binaryExamplePerron]
  linarith

/-- Paper: e:binary, the second algebraic conjugate is outside the unit disk. -/
theorem binaryExample_conjugate_lt_neg_one : binaryExampleConjugate < -1 := by
  have hs : 3 < Real.sqrt 13 := by
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  dsimp [binaryExampleConjugate]
  linarith

/-- Paper: e:binary, the roots have sum one. -/
theorem binaryExample_root_sum : binaryExamplePerron + binaryExampleConjugate = 1 := by
  dsimp [binaryExamplePerron, binaryExampleConjugate]
  ring

/-- Paper: e:binary, the roots have product minus three. -/
theorem binaryExample_root_product : binaryExamplePerron * binaryExampleConjugate = -3 := by
  dsimp [binaryExamplePerron, binaryExampleConjugate]
  nlinarith [binaryExample_sqrt_sq]

/-- Paper: e:binary, these are all real roots of the characteristic polynomial. -/
theorem binaryExample_real_roots_iff (x : ℝ) :
    x ^ 2 - x - 3 = 0 ↔ x = binaryExamplePerron ∨ x = binaryExampleConjugate := by
  have hfactor : (x - binaryExamplePerron) * (x - binaryExampleConjugate) =
      x ^ 2 - x - 3 := by
    calc
      _ = x ^ 2 - (binaryExamplePerron + binaryExampleConjugate) * x +
          binaryExamplePerron * binaryExampleConjugate := by ring
      _ = _ := by rw [binaryExample_root_sum, binaryExample_root_product]; ring
  rw [← hfactor, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Paper: e:binary, irrationality prevents a rational linear factor. -/
theorem binaryExample_perron_irrational : Irrational binaryExamplePerron := by
  have h := (Nat.Prime.irrational_sqrt (show Nat.Prime 13 by decide)).ratCast_add 1
  simpa [binaryExamplePerron] using h.div_ratCast (show (2 : ℚ) ≠ 0 by norm_num)

/-- Paper: e:binary, the other real root is irrational as well. -/
theorem binaryExample_conjugate_irrational : Irrational binaryExampleConjugate := by
  have h := (Nat.Prime.irrational_sqrt (show Nat.Prime 13 by decide)).ratCast_sub 1
  simpa [binaryExampleConjugate] using h.div_ratCast (show (2 : ℚ) ≠ 0 by norm_num)

/-- Paper: e:binary, the polynomial is genuinely irreducible over the rationals. -/
theorem binaryExample_polynomial_irreducible :
    Irreducible (X ^ 2 - X - 3 : ℚ[X]) := by
  have hdegree : (X ^ 2 - X - 3 : ℚ[X]).natDegree = 2 := by
    convert (Polynomial.natDegree_quadratic (a := (1 : ℚ)) (b := -1) (c := -3)
      (by norm_num)) using 1 <;> simp [sub_eq_add_neg, Polynomial.C_ofNat]
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · simp [hdegree]
  intro x hx
  have hxq : x ^ 2 - x - 3 = 0 := by simpa [Polynomial.IsRoot] using hx
  have hxr : (x : ℝ) ^ 2 - (x : ℝ) - 3 = 0 := by exact_mod_cast hxq
  rcases (binaryExample_real_roots_iff (x : ℝ)).mp hxr with hp | hc
  · exact binaryExample_perron_irrational ⟨x, hp⟩
  · exact binaryExample_conjugate_irrational ⟨x, hc⟩

/-- Paper: e:binary, the monicity needed for the algebraic-integer and
minimal-polynomial assertions is checked separately. -/
theorem binaryExample_polynomial_monic (R : Type*) [CommRing R] [Nontrivial R] :
    (X ^ 2 - X - 3 : R[X]).Monic := by
  have hdegree : (X + C (3 : R) : R[X]).degree < 2 := by
    rw [Polynomial.degree_X_add_C]
    decide
  simpa only [sub_add_eq_sub_sub, Polynomial.C_ofNat] using
    (Polynomial.monic_X_pow_sub (p := X + C (3 : R)) (n := 2) hdegree)

/-- Paper: e:binary, the displayed quadratic is the actual minimal polynomial
of the positive root, not merely an annihilating incidence polynomial. -/
theorem binaryExample_minpoly :
    minpoly ℚ binaryExamplePerron = (X ^ 2 - X - 3 : ℚ[X]) := by
  symm
  apply minpoly.eq_of_irreducible_of_monic binaryExample_polynomial_irreducible
  · simpa only [map_sub, map_pow, Polynomial.aeval_X, map_ofNat] using
      binaryExample_roots.1
  · exact binaryExample_polynomial_monic ℚ

/-- Paper: e:binary, the Perron root is an algebraic integer. -/
theorem binaryExample_perron_integral : IsIntegral ℤ binaryExamplePerron := by
  refine ⟨X ^ 2 - X - 3, binaryExample_polynomial_monic ℤ, ?_⟩
  simpa using binaryExample_roots.1

/-- Paper: e:binary, the positive root strictly dominates its conjugate. -/
theorem binaryExample_perron_dominates : |binaryExampleConjugate| < binaryExamplePerron := by
  rw [abs_of_neg (lt_trans binaryExample_conjugate_lt_neg_one (by norm_num))]
  linarith [binaryExample_root_sum]

/-- Paper: e:binary, the positive root has the actual positive eigenvector. -/
theorem binaryExample_perron_eigenvector :
    binaryExampleMatrix ℝ *ᵥ ![binaryExamplePerron, 1] =
      binaryExamplePerron • ![binaryExamplePerron, 1] := by
  ext i
  fin_cases i <;> simp [binaryExampleMatrix, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, pow_two] <;> nlinarith [binaryExample_roots.1]

/-- The usual Pisot-number property: a real algebraic integer greater than one,
all of whose other complex conjugates have modulus strictly less than one.
Complex conjugates are expressed by the rational minimal polynomial. -/
def IsPisotNumber (θ : ℝ) : Prop :=
  1 < θ ∧ IsIntegral ℤ θ ∧
    ∀ z : ℂ, Polynomial.aeval z (minpoly ℚ θ) = 0 →
      z ≠ (θ : ℂ) → ‖z‖ < 1

/-- Paper: e:binary, the example is not Pisot: its minimal polynomial has a distinct
conjugate of modulus greater than one. -/
theorem binaryExample_not_pisot : ¬ IsPisotNumber binaryExamplePerron := by
  intro hPisot
  have hroot : Polynomial.aeval (binaryExampleConjugate : ℂ)
      (minpoly ℚ binaryExamplePerron) = 0 := by
    rw [binaryExample_minpoly]
    simp only [map_sub, map_pow, Polynomial.aeval_X, map_ofNat]
    exact_mod_cast binaryExample_roots.2
  have hne : (binaryExampleConjugate : ℂ) ≠ (binaryExamplePerron : ℂ) := by
    intro heq
    have hr := Complex.ofReal_injective heq
    linarith [binaryExample_conjugate_lt_neg_one, binaryExample_perron_gt_two]
  have hnorm := hPisot.2.2 (binaryExampleConjugate : ℂ) hroot hne
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg
    (lt_trans binaryExample_conjugate_lt_neg_one (by norm_num))] at hnorm
  linarith [binaryExample_conjugate_lt_neg_one]

end GelfondSarnak.Spectral
