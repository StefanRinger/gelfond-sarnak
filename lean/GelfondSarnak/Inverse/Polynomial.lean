module

public import GelfondSarnak.Differencing.Polynomial
public import GelfondSarnak.Inverse.Differences
public import GelfondSarnak.Inverse.Parameters

@[expose] public section

/-! # Exact polynomial bookkeeping in the inverse induction -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak

open Polynomial

/-- Paper: a:weyl-inverse. Evaluation of the signed polynomial difference at an integer. -/
theorem eval_polynomialDifference (P : ℝ[X]) (h n : ℤ) :
    (polynomialDifference h P).eval (n : ℝ) = P.eval (n : ℝ) - P.eval ((n + h : ℤ) : ℝ) := by
  simp only [polynomialDifference, eval_sub, taylor_apply, eval_comp, eval_add, eval_X,
    eval_C, Int.cast_add]

/-- Paper: a:weyl-inverse. Every original difference fiber has doubled near-integrality error. -/
theorem polynomialDifference_near (P : ℝ[X]) (A : Finset ℤ) (eta : ℝ)
    (hnear : ∀ n ∈ A, circleNorm (P.eval (n : ℝ)) ≤ eta)
    (h n : ℤ) (hn : n ∈ differenceFiber A h) :
    circleNorm ((polynomialDifference h P).eval (n : ℝ)) ≤ 2 * eta := by
  obtain ⟨hnA, hplus⟩ := Finset.mem_filter.1 hn
  rw [eval_polynomialDifference]
  exact (circleNorm_sub_le _ _).trans (by linarith [hnear n hnA, hnear (n + h) hplus])

/-- Paper: a:weyl-inverse. Remove the coefficient at the selected upper degree. -/
def polynomialTruncation (P : ℝ[X]) (d : ℕ) : ℝ[X] := P - C (P.coeff d) * X ^ d

/-- Paper: a:weyl-inverse. Removing the top coefficient lowers the upper degree by one. -/
theorem natDegree_polynomialTruncation_le (P : ℝ[X]) {d : ℕ} (hP : P.natDegree ≤ d + 1) :
    (polynomialTruncation P (d + 1)).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.2
  intro n hn
  by_cases he : n = d + 1
  · subst n
    simp [polynomialTruncation, coeff_C_mul, coeff_X_pow]
  · have hlt : P.natDegree < n := by omega
    simp [polynomialTruncation, coeff_C_mul, coeff_X_pow,
      coeff_eq_zero_of_natDegree_lt hlt, he, Ne.symm he]

/-- Paper: a:weyl-inverse. Lower coefficients remain unchanged when the selected top coefficient is
removed. -/
theorem coeff_polynomialTruncation_lt (P : ℝ[X]) {d i : ℕ} (hi : i < d) :
    (polynomialTruncation P d).coeff i = P.coeff i := by
  simp [polynomialTruncation, coeff_C_mul, coeff_X_pow, hi.ne, hi.ne']

/-- Paper: a:weyl-inverse. Evaluation of the truncated polynomial is exact. -/
theorem eval_polynomialTruncation (P : ℝ[X]) (d : ℕ) (x : ℝ) :
    (polynomialTruncation P d).eval x = P.eval x - P.coeff d * x ^ d := by
  simp only [polynomialTruncation, eval_sub, eval_mul, eval_C, eval_pow, eval_X]

/-- Paper: a:weyl-inverse. The scaled lower-degree polynomial inherits the explicit `T^(60C)` error
budget. -/
theorem scaled_truncation_near (P : ℝ[X]) (d Cexp : ℕ) (Q : ℕ) (T Y eta : ℝ)
    (hT : 8 ≤ T) (hC : 1 ≤ Cexp) (hY : 0 < Y) (heta : 0 ≤ eta)
    (hQ : (Q : ℝ) ≤ T ^ (56 * Cexp))
    (htop : circleNorm ((Q : ℝ) * P.coeff d) ≤ eta * T ^ (55 * Cexp) / Y ^ d)
    (hdegree : (2 : ℝ) ^ d ≤ T ^ Cexp) (n : ℤ)
    (hn : 0 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y)
    (hnear : circleNorm (P.eval (n : ℝ)) ≤ eta) :
    circleNorm ((C (Q : ℝ) * polynomialTruncation P d).eval (n : ℝ)) ≤
      eta * T ^ (60 * Cexp) := by
  have hT0 : 0 < T := by linarith
  have hnInt : 0 ≤ n := by exact_mod_cast hn.1
  have hnCast : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hnInt
  have he : (C (Q : ℝ) * polynomialTruncation P d).eval (n : ℝ) =
      (Q : ℝ) * P.eval (n : ℝ) - ((n.toNat ^ d : ℕ) : ℝ) * ((Q : ℝ) * P.coeff d) := by
    rw [eval_mul, eval_C, eval_polynomialTruncation, Nat.cast_pow, hnCast]
    ring
  rw [he]
  have hfirst := (circleNorm_nat_mul_le Q _).trans
    (mul_le_mul_of_nonneg_left hnear (Nat.cast_nonneg _))
  have hfirst' : (Q : ℝ) * eta ≤ eta * T ^ (56 * Cexp) := by
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hQ heta
  have hsecond := (circleNorm_nat_mul_le (n.toNat ^ d) _).trans
    (mul_le_mul_of_nonneg_left htop (Nat.cast_nonneg _))
  have hpow : ((n.toNat ^ d : ℕ) : ℝ) ≤ (2 * Y) ^ d := by
    rw [Nat.cast_pow, hnCast]
    exact pow_le_pow_left₀ hn.1 hn.2 d
  have hnonneg : 0 ≤ eta * T ^ (55 * Cexp) / Y ^ d := by positivity
  have hp := mul_le_mul_of_nonneg_right hpow hnonneg
  have hcancel : (2 * Y) ^ d * (eta * T ^ (55 * Cexp) / Y ^ d) =
      eta * T ^ (55 * Cexp) * 2 ^ d := by
    rw [mul_pow]
    field_simp <;> ring
  rw [hcancel] at hp
  have hdegreeMul := mul_le_mul_of_nonneg_left hdegree (by positivity : 0 ≤ eta * T ^ (55 * Cexp))
  have hjoin : eta * T ^ (55 * Cexp) * T ^ Cexp = eta * T ^ (56 * Cexp) := by
    rw [mul_assoc, ← pow_add, show 55 * Cexp + Cexp = 56 * Cexp by omega]
  rw [hjoin] at hdegreeMul
  have htwo : (2 : ℝ) ≤ T ^ (4 * Cexp) := by
    have hh := eight_le_scale_pow hT (by omega : 1 ≤ 4 * Cexp)
    linarith
  have hlast := mul_le_mul_of_nonneg_left htwo (by positivity : 0 ≤ eta * T ^ (56 * Cexp))
  have hjoin' : eta * T ^ (56 * Cexp) * T ^ (4 * Cexp) = eta * T ^ (60 * Cexp) := by
    rw [mul_assoc, ← pow_add, show 56 * Cexp + 4 * Cexp = 60 * Cexp by omega]
  rw [hjoin'] at hlast
  have hh := circleNorm_sub_le ((Q : ℝ) * P.eval (n : ℝ))
    (((n.toNat ^ d : ℕ) : ℝ) * ((Q : ℝ) * P.coeff d))
  linarith

end GelfondSarnak
