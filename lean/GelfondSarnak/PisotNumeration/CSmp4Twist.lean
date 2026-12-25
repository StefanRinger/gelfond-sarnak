import GelfondSarnak.PisotNumeration.CSmp4Core
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# The polynomial twist of a datum

Paper, proof of Proposition `c:arithmetic-sampling`: for the datum at `(y, u)` the twist
`Q_0` of the character becomes the real polynomial `∑_i ±Q_0(m_i(y + x + D_* u t))` in the
variables `(x, t)`, of total degree at most `deg Q_0`.

* `csmp4Lin a b c = a + b X_0 + c X_1`, of total degree `≤ 1`;
* `csmp4_totalDegree_aeval`: `Q_0 ∘ (linear)` has total degree `≤ deg Q_0`;
* `csmp4Twist`: the twist `∑_i sgn_i Q_0(m_i(y + x + D t))`, with its evaluation
  (`csmp4_twist_eval`) and its degree (`csmp4_twist_degree`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open MvPolynomial

/-- The affine polynomial `a + b x + c t`. -/
def csmp4Lin (a b c : ℝ) : MvPolynomial (Fin 2) ℝ := C a + C b * X 0 + C c * X 1

theorem csmp4Lin_eval (a b c x t : ℝ) :
    MvPolynomial.eval ![x, t] (csmp4Lin a b c) = a + b * x + c * t := by
  simp [csmp4Lin]

theorem csmp4Lin_totalDegree (a b c : ℝ) : (csmp4Lin a b c).totalDegree ≤ 1 := by
  unfold csmp4Lin
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · rw [totalDegree_C]; exact zero_le_one
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact (totalDegree_X _).le)
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact (totalDegree_X _).le)

/-- A polynomial in an affine form has total degree at most its degree. -/
theorem csmp4_totalDegree_aeval (Q : Polynomial ℝ) (L : MvPolynomial (Fin 2) ℝ)
    (hL : L.totalDegree ≤ 1) : (Polynomial.aeval L Q).totalDegree ≤ Q.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun l hl => ?_)
  rw [Finset.mem_range] at hl
  refine (totalDegree_smul_le _ _).trans ((totalDegree_pow _ _).trans ?_)
  calc l * L.totalDegree ≤ l * 1 := Nat.mul_le_mul_left _ hL
    _ ≤ Q.natDegree := by omega

theorem csmp4_eval_aeval (Q : Polynomial ℝ) (L : MvPolynomial (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    MvPolynomial.eval v (Polynomial.aeval L Q) = Q.eval (MvPolynomial.eval v L) := by
  have h := Polynomial.aeval_algHom_apply (MvPolynomial.aeval v) L Q
  have e1 : ∀ p : MvPolynomial (Fin 2) ℝ, MvPolynomial.aeval v p = MvPolynomial.eval v p :=
    fun p => rfl
  rw [e1, e1] at h
  rw [← h, Polynomial.coe_aeval_eq_eval]

/-- The twist `∑_i sgn_i Q_0(m_i (y + x + D t))` of a datum. -/
def csmp4Twist {ng : ℕ} (Q : Polynomial ℝ) (sgn : Fin ng → ℝ) (m : Fin ng → ℝ) (y D : ℝ) :
    MvPolynomial (Fin 2) ℝ :=
  ∑ i, C (sgn i) * Polynomial.aeval (csmp4Lin (m i * y) (m i) (m i * D)) Q

theorem csmp4_twist_eval {ng : ℕ} (Q : Polynomial ℝ) (sgn : Fin ng → ℝ) (m : Fin ng → ℝ)
    (y D x t : ℝ) :
    MvPolynomial.eval ![x, t] (csmp4Twist Q sgn m y D) =
      ∑ i, sgn i * Q.eval (m i * (y + x + D * t)) := by
  unfold csmp4Twist
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, eval_C, csmp4_eval_aeval, csmp4Lin_eval]
  congr 2
  ring

theorem csmp4_twist_degree {ng : ℕ} (Q : Polynomial ℝ) (sgn : Fin ng → ℝ) (m : Fin ng → ℝ)
    (y D : ℝ) : (csmp4Twist Q sgn m y D).totalDegree ≤ Q.natDegree := by
  unfold csmp4Twist
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact csmp4_totalDegree_aeval Q _ (csmp4Lin_totalDegree _ _ _)

end GelfondSarnak.PisotNumeration
