import GelfondSarnak.Spectral.Substitution
import Mathlib.Algebra.BigOperators.Fin

/-!
# Necessary entry conditions for primitive binary matrices

The proof uses only multiplication of actual two-by-two natural matrices.
A zero off-diagonal entry persists in every power. If both diagonal
entries vanish, every power has a zero diagonal pair or a zero
off-diagonal pair. Either obstruction excludes a strictly positive power.
-/

set_option autoImplicit false

namespace GelfondSarnak.Spectral

/-- A zero upper off-diagonal entry persists in every matrix power. -/
theorem binary_matrix_pow_upper_zero (M : Matrix (Fin 2) (Fin 2) ℕ)
    (hzero : M 0 1 = 0) (n : ℕ) : (M ^ n) 0 1 = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [hzero, ih, mul_zero, zero_mul, zero_add]

/-- A zero lower off-diagonal entry persists in every matrix power. -/
theorem binary_matrix_pow_lower_zero (M : Matrix (Fin 2) (Fin 2) ℕ)
    (hzero : M 1 0 = 0) (n : ℕ) : (M ^ n) 1 0 = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [hzero, ih, mul_zero, zero_mul, zero_add]

/-- Paper: e:binary. If both diagonal entries vanish, the zero entry
pair alternates under multiplication, so no power can be strictly positive. -/
theorem binary_matrix_pow_zero_pair (M : Matrix (Fin 2) (Fin 2) ℕ)
    (h00 : M 0 0 = 0) (h11 : M 1 1 = 0) (n : ℕ) :
    ((M ^ n) 0 0 = 0 ∧ (M ^ n) 1 1 = 0) ∨
      ((M ^ n) 0 1 = 0 ∧ (M ^ n) 1 0 = 0) := by
  induction n with
  | zero => right; simp
  | succ n ih =>
    rcases ih with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · right
      constructor <;> rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two] <;>
        simp only [h00, h11, h0, h1, mul_zero, zero_mul, zero_add]
    · left
      constructor <;> rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two] <;>
        simp only [h00, h11, h0, h1, mul_zero, zero_mul, zero_add]

/-- Paper: e:binary. A primitive binary incidence matrix has both
cross-letter entries positive and has positive trace. These facts are
derived from the existence of a strictly positive power, with no
additional irreducibility, trace or Perron hypothesis. -/
theorem primitive_binary_matrix_entries (M : Matrix (Fin 2) (Fin 2) ℕ)
    (hprim : ∃ n : ℕ, 0 < n ∧ ∀ i j : Fin 2, 0 < (M ^ n) i j) :
    0 < M 0 1 ∧ 0 < M 1 0 ∧ 0 < M 0 0 + M 1 1 := by
  obtain ⟨n, _, hn⟩ := hprim
  refine ⟨Nat.pos_of_ne_zero ?_, Nat.pos_of_ne_zero ?_, Nat.pos_of_ne_zero ?_⟩
  · intro hz
    have hp := hn 0 1
    rw [binary_matrix_pow_upper_zero M hz n] at hp
    exact (Nat.lt_irrefl 0) hp
  · intro hz
    have hp := hn 1 0
    rw [binary_matrix_pow_lower_zero M hz n] at hp
    exact (Nat.lt_irrefl 0) hp
  · intro hz
    have h00 : M 0 0 = 0 := Nat.eq_zero_of_add_eq_zero_right hz
    have h11 : M 1 1 = 0 := Nat.eq_zero_of_add_eq_zero_left hz
    rcases binary_matrix_pow_zero_pair M h00 h11 n with hdiag | hoff
    · have hp := hn 0 0
      rw [hdiag.1] at hp
      exact (Nat.lt_irrefl 0) hp
    · have hp := hn 0 1
      rw [hoff.1] at hp
      exact (Nat.lt_irrefl 0) hp

end GelfondSarnak.Spectral
