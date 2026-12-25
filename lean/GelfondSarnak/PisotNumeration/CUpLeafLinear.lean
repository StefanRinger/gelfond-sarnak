import GelfondSarnak.PisotNumeration.CUpStatement
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Order.Round

/-!
# The leaf linearization

Paper: c:leaf-linearization. At a leaf `e` with displacement step `D = D_e` and base point
`z = z(e)`, if all higher Taylor rows are returned,
`‖q_b(D^i Φ_{ι,i}(z))‖ ≤ δ` for `2 ≤ i ≤ s` (with `Φ_{ι,i} = P_ι^{(i)}/i!`, the Hasse
derivative), then subtracting nearest-integer coefficients gives
`q_b(P(z + D y)) = q_b(P(z)) + y q_b(D Φ_{ι,1}(z)) + E(y) (mod ℤ^d)` at integer `y`, where `E`
is a real polynomial (in each coordinate) with `|E(y)| ≤ s δ (3Y)^s` on the whole real interval
`|y| ≤ 3Y`; with the paper's budget `s N^{-γ_u/2} (3Y_1)^s ≤ Q^{-200}` this is `Q^{-200}`.
The coordinate map is `q_b x = x • w`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open Polynomial
open scoped BigOperators

/-- Taylor expansion through the Hasse derivatives. -/
theorem cupLeaf_eval_add_eq_sum {s : ℕ} (P : ℝ[X]) (hP : P.natDegree ≤ s) (z h : ℝ) :
    P.eval (z + h) = ∑ i ∈ Finset.range (s + 1), (hasseDeriv i P).eval z * h ^ i := by
  have ht : (taylor z P).natDegree < s + 1 := by
    rw [natDegree_taylor]; omega
  rw [add_comm, ← taylor_eval, eval_eq_sum_range' ht]
  simp only [taylor_coeff]

/-- Paper: c:leaf-linearization. -/
theorem cup_leaf_linearization {d s : ℕ} (hs : 1 ≤ s) (P : ℝ[X]) (hP : P.natDegree ≤ s)
    (w : Fin d → ℝ) (z D δ Y : ℝ) (hY : 1 ≤ 3 * Y) (hδ : 0 ≤ δ)
    (hret : ∀ i, 2 ≤ i → i ≤ s → ∀ m,
      circleNorm (D ^ i * (hasseDeriv i P).eval z * w m) ≤ δ) :
    ∃ E : Fin d → ℝ[X], (∀ m, (E m).natDegree ≤ s) ∧
      (∀ m (y : ℝ), |y| ≤ 3 * Y → |(E m).eval y| ≤ s * δ * (3 * Y) ^ s) ∧
      ∀ y : ℤ, ∃ n : Fin d → ℤ, ∀ m,
        P.eval (z + D * y) * w m = P.eval z * w m + (y : ℝ) * (D * (hasseDeriv 1 P).eval z * w m) +
          (E m).eval (y : ℝ) + n m := by
  let a : ℕ → Fin d → ℝ := fun i m => D ^ i * (hasseDeriv i P).eval z * w m
  let E : Fin d → ℝ[X] := fun m =>
    ∑ i ∈ Finset.Ico 2 (s + 1), C (a i m - round (a i m)) * X ^ i
  have hEval (m : Fin d) (y : ℝ) :
      (E m).eval y = ∑ i ∈ Finset.Ico 2 (s + 1), (a i m - round (a i m)) * y ^ i := by
    simp only [E, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  refine ⟨E, ?_, ?_, ?_⟩
  · intro m
    apply natDegree_sum_le_of_forall_le
    intro i hi
    have hi' := (Finset.mem_Ico.mp hi).2
    exact (natDegree_C_mul_X_pow_le _ i).trans (by omega)
  · intro m y hy
    rw [hEval]
    calc
      |∑ i ∈ Finset.Ico 2 (s + 1), (a i m - round (a i m)) * y ^ i|
          ≤ ∑ i ∈ Finset.Ico 2 (s + 1), |(a i m - round (a i m)) * y ^ i| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.Ico 2 (s + 1), δ * (3 * Y) ^ s := by
            apply Finset.sum_le_sum
            intro i hi
            obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hi
            rw [abs_mul, abs_pow]
            have hround : |a i m - round (a i m)| ≤ δ := by
              rw [← circleNorm_eq_abs_sub_round]; exact hret i hi1 (by omega) m
            have hpow : |y| ^ i ≤ (3 * Y) ^ s :=
              (pow_le_pow_left₀ (abs_nonneg y) hy i).trans (pow_le_pow_right₀ hY (by omega))
            exact mul_le_mul hround hpow (pow_nonneg (abs_nonneg y) i) hδ
      _ = ((s + 1 - 2 : ℕ) : ℝ) * (δ * (3 * Y) ^ s) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ s * δ * (3 * Y) ^ s := by
            rw [mul_assoc]
            apply mul_le_mul_of_nonneg_right _ (mul_nonneg hδ (pow_nonneg (by linarith) s))
            exact_mod_cast (show s + 1 - 2 ≤ s by omega)
  · intro y
    refine ⟨fun m => ∑ i ∈ Finset.Ico 2 (s + 1), round (a i m) * y ^ i, fun m => ?_⟩
    rw [hEval, cupLeaf_eval_add_eq_sum P hP, Finset.sum_mul,
      ← Finset.sum_range_add_sum_Ico _ (show 2 ≤ s + 1 by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hasseDeriv_zero,
      LinearMap.id_apply, pow_zero, mul_one, pow_one, zero_add]
    push_cast
    have hterm (i : ℕ) : (hasseDeriv i P).eval z * (D * (y : ℝ)) ^ i * w m =
        (a i m - round (a i m)) * (y : ℝ) ^ i + (round (a i m) : ℝ) * (y : ℝ) ^ i := by
      simp only [a]; ring
    simp only [hterm, Finset.sum_add_distrib]
    ring

end GelfondSarnak.PisotNumeration
