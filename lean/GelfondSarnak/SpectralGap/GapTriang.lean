import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Triangular form with small off-diagonal part

Paper: e:period-test. Every complex square matrix is similar to an upper triangular one; after
a diagonal rescaling the strictly upper part is as small as we like. This replaces the Jordan
scaling of the paper: the constant block of the transfer operator becomes a diagonal matrix of
eigenvalues plus a small perturbation.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open Matrix
open scoped BigOperators

/-- An invertible matrix with a prescribed nonzero first column. -/
private theorem gap_exists_unit_col {n : ℕ} (v : Fin (n + 1) → ℂ) (hv : v ≠ 0) :
    ∃ Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ, IsUnit Q ∧ ∀ i, Q i 0 = v i := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra h; push Not at h; exact hv (funext h)
  let τ := Equiv.swap (0 : Fin (n + 1)) k
  let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    Matrix.of fun i j => if j = 0 then v i else if i = τ j then 1 else 0
  refine ⟨Q, ?_, fun i => by simp [Q]⟩
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  have hQ : ∀ (w : Fin (n + 1) → ℂ) i, (Q *ᵥ w) i = v i * w 0 + if τ i = 0 then 0 else w (τ i) := by
    intro w i
    simp only [Q, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [Fin.sum_univ_succ]
    simp only [if_true, Fin.succ_ne_zero, if_false]
    congr 1
    by_cases hi : τ i = 0
    · rw [if_pos hi]
      apply Finset.sum_eq_zero
      intro j _
      have : i ≠ τ j.succ := by
        intro h; rw [h, Equiv.swap_apply_self] at hi; exact Fin.succ_ne_zero _ hi
      simp [this]
    · rw [if_neg hi]
      obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 hi
      rw [Finset.sum_eq_single j]
      · have : i = τ j.succ := by rw [hj, Equiv.swap_apply_self]
        rw [if_pos this, one_mul, hj]
      · intro j' _ hj'
        have : i ≠ τ j'.succ := by
          intro h; apply hj'; apply Fin.succ_injective
          rw [hj, h, Equiv.swap_apply_self]
        simp [this]
      · simp
  have h0 : x 0 = y 0 := by
    have := congrFun hxy k
    rw [hQ, hQ] at this
    have hτ : τ k = 0 := Equiv.swap_apply_right _ _
    simp only [hτ, if_true, add_zero] at this
    exact mul_left_cancel₀ hk this
  funext j
  by_cases hj : j = 0
  · rw [hj, h0]
  · have := congrFun hxy (τ j)
    rw [hQ, hQ, Equiv.swap_apply_self, h0] at this
    simp only [hj, if_false] at this
    exact add_left_cancel this

/-- Paper: e:period-test. Every complex matrix is similar to an upper triangular one. -/
theorem gap_exists_triangular : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
    ∃ P T : Matrix (Fin n) (Fin n) ℂ, IsUnit P ∧ A * P = P * T ∧ T.IsUpperTriangular
  | 0, A => ⟨1, A, isUnit_one, by simp, fun i => Fin.elim0 i⟩
  | n + 1, A => by
    classical
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' A)
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hAv : A *ᵥ v = μ • v := by
      have := hv.apply_eq_smul; simpa using this
    obtain ⟨Q, hQ, hQ0⟩ := gap_exists_unit_col v hv.2
    let A1 := Q⁻¹ * A * Q
    have hQinv : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q ((Matrix.isUnit_iff_isUnit_det Q).1 hQ)
    have hQinv' : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q ((Matrix.isUnit_iff_isUnit_det Q).1 hQ)
    have hcol : ∀ i, A1 i 0 = if i = 0 then μ else 0 := by
      intro i
      have hQv : Q *ᵥ (Pi.single 0 1) = v := by
        funext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply, hQ0]
      have : A1 *ᵥ (Pi.single 0 1) = μ • Pi.single 0 1 := by
        simp only [A1, ← Matrix.mulVec_mulVec, hQv, hAv, Matrix.mulVec_smul]
        rw [← hQv, Matrix.mulVec_mulVec, hQinv, Matrix.one_mulVec]
      have h3 : (A1 *ᵥ Pi.single 0 1) i = A1 i 0 := by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [← h3, this]; by_cases hi : i = 0 <;> simp [hi, Pi.single_apply]
    obtain ⟨P', T', hP', hAP', hT'⟩ := gap_exists_triangular n (A1.submatrix Fin.succ Fin.succ)
    let P2 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun i j =>
      Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => P' i' j') j) i
    let T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun i j =>
      Fin.cases (Fin.cases μ (fun j' => ∑ l, A1 0 l.succ * P' l j') j)
        (fun i' => Fin.cases 0 (fun j' => T' i' j') j) i
    have hP2 : IsUnit P2 := by
      rw [← Matrix.mulVec_injective_iff_isUnit] at hP' ⊢
      intro x y hxy
      have h0 : x 0 = y 0 := by
        have := congrFun hxy 0
        simpa [P2, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using this
      have hs : (fun i : Fin n => x i.succ) = fun i => y i.succ := by
        apply hP'
        funext i
        have := congrFun hxy i.succ
        simpa [P2, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using this
      funext j
      refine Fin.cases h0 (fun j => congrFun hs j) j
    have hA1 : A1 * P2 = P2 * T := by
      ext i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · simp [P2, T, Matrix.mul_apply, Fin.sum_univ_succ, hcol]
      · simp [P2, T, Matrix.mul_apply, Fin.sum_univ_succ]
      · simp [P2, T, Matrix.mul_apply, Fin.sum_univ_succ, hcol]
      · have := congrFun (congrFun hAP' i) j
        simp only [Matrix.mul_apply, Matrix.submatrix_apply] at this
        simp [P2, T, Matrix.mul_apply, Fin.sum_univ_succ, hcol, this]
    refine ⟨Q * P2, T, hQ.mul hP2, ?_, ?_⟩
    · calc A * (Q * P2) = Q * (A1 * P2) := by
            simp only [A1, ← Matrix.mul_assoc, hQinv', Matrix.one_mul]
        _ = Q * P2 * T := by rw [hA1, Matrix.mul_assoc]
    · intro i j hij
      revert hij
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · intro h; exact absurd h (lt_irrefl _)
      · intro h; exact absurd h (not_lt.2 (Fin.zero_le _))
      · intro _; simp [T]
      · intro h
        simp only [T, Matrix.of_apply, Fin.cases_succ]
        exact hT' (Fin.succ_lt_succ_iff.1 h)

/-- Paper: e:period-test. Triangular form with arbitrarily small strictly upper part: every
diagonal entry is an eigenvalue, and the entry sum of the off-diagonal part is at most `ε`. -/
theorem gap_exists_near_diagonal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (J : Matrix (Fin n) (Fin n) ℂ) (δ : Fin n → ℂ) (N : Matrix (Fin n) (Fin n) ℂ),
      IsUnit J ∧ A * J = J * (Matrix.diagonal δ + N) ∧ (∀ i, N i i = 0) ∧
      (∑ i, ∑ j, ‖N i j‖) ≤ ε ∧ ∀ i, (A - Matrix.scalar (Fin n) (δ i)).det = 0 := by
  classical
  obtain ⟨P, T, hP, hAP, hT⟩ := gap_exists_triangular n A
  set C : ℝ := ∑ i, ∑ j, ‖T i j‖ + 1
  have hC : 0 < C := by positivity
  set t : ℝ := min (ε / C) 1
  have ht0 : 0 < t := lt_min (div_pos hε hC) one_pos
  have ht1 : t ≤ 1 := min_le_right _ _
  let S : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i => ((t : ℂ) ^ (i : ℕ))
  let Si : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i => ((t : ℂ)⁻¹ ^ (i : ℕ))
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
  have hSS : S * Si = 1 := by
    simp only [S, Si, Matrix.diagonal_mul_diagonal, ← mul_pow, mul_inv_cancel₀ htc, one_pow,
      Matrix.diagonal_one]
  have hSiS : Si * S = 1 := by
    simp only [S, Si, Matrix.diagonal_mul_diagonal, ← mul_pow, inv_mul_cancel₀ htc, one_pow,
      Matrix.diagonal_one]
  let T2 := Si * T * S
  have hT2 : ∀ i j, T2 i j = (t : ℂ)⁻¹ ^ (i : ℕ) * T i j * (t : ℂ) ^ (j : ℕ) := by
    intro i j; simp [T2, S, Si, Matrix.mul_diagonal, Matrix.diagonal_mul]
  let N : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => if i = j then 0 else T2 i j
  have hT2N : T2 = Matrix.diagonal (fun i => T i i) + N := by
    ext i j
    by_cases h : i = j
    · subst h; simp [N, hT2]; field_simp
    · simp [N, h]
  refine ⟨P * S, fun i => T i i, N, hP.mul ?_, ?_, fun i => by simp [N], ?_, ?_⟩
  · exact ⟨⟨S, Si, hSS, hSiS⟩, rfl⟩
  · rw [← hT2N]
    calc A * (P * S) = P * T * S := by rw [← Matrix.mul_assoc, hAP]
      _ = P * S * (Si * T * S) := by
          simp only [← Matrix.mul_assoc]; rw [Matrix.mul_assoc P S Si, hSS, Matrix.mul_one]
  · have hb : ∀ i j, ‖N i j‖ ≤ t * ‖T i j‖ := by
      intro i j
      by_cases h : i = j
      · simp [N, h]; positivity
      rcases lt_or_gt_of_ne h with hij | hij
      · simp only [N, Matrix.of_apply, if_neg h, hT2, norm_mul, norm_pow, norm_inv,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
        have hk : (j : ℕ) = (i : ℕ) + ((j : ℕ) - (i : ℕ)) := by omega
        have hpos : 1 ≤ (j : ℕ) - (i : ℕ) := by have : (i : ℕ) < j := hij; omega
        have e : t⁻¹ ^ (i : ℕ) * (t ^ (i : ℕ) * t ^ ((j : ℕ) - (i : ℕ))) =
            t ^ ((j : ℕ) - (i : ℕ)) := by
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ ht0.ne', one_pow, one_mul]
        rw [hk, pow_add, show t⁻¹ ^ (i : ℕ) * ‖T i j‖ * (t ^ (i : ℕ) * t ^ ((j : ℕ) - (i : ℕ)))
          = ‖T i j‖ * (t⁻¹ ^ (i : ℕ) * (t ^ (i : ℕ) * t ^ ((j : ℕ) - (i : ℕ)))) by ring, e]
        have : t ^ ((j : ℕ) - (i : ℕ)) ≤ t := by
          calc t ^ ((j : ℕ) - (i : ℕ)) ≤ t ^ 1 := pow_le_pow_of_le_one ht0.le ht1 hpos
            _ = t := pow_one t
        nlinarith [norm_nonneg (T i j)]
      · simp [N, h, hT2, hT hij]
    calc (∑ i, ∑ j, ‖N i j‖) ≤ ∑ i, ∑ j, t * ‖T i j‖ :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hb i j
      _ = t * (C - 1) := by simp [C, Finset.mul_sum]
      _ ≤ (ε / C) * C := by
          have : t ≤ ε / C := min_le_left _ _
          have h1 : C - 1 ≤ C := by linarith
          have h2 : 0 ≤ C - 1 := by simp [C]; positivity
          calc t * (C - 1) ≤ (ε / C) * (C - 1) := mul_le_mul_of_nonneg_right this h2
            _ ≤ (ε / C) * C := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ε := by field_simp
  · intro i
    have hU : T.IsUpperTriangular := hT
    have hdetP : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).1 hP
    have key : (A - Matrix.scalar (Fin n) (T i i)) * P = P * (T - Matrix.scalar (Fin n) (T i i)) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, hAP,
        (Matrix.scalar_commute (T i i) (fun _ => Commute.all _ _) P).eq]
    have htri : (T - Matrix.scalar (Fin n) (T i i)).IsUpperTriangular := by
      intro a b hab
      simp only [Matrix.scalar_apply, Matrix.sub_apply, hU hab, zero_sub, neg_eq_zero]
      exact Matrix.diagonal_apply_ne _ (ne_of_lt (show b < a from hab)).symm
    have hdet0 : (T - Matrix.scalar (Fin n) (T i i)).det = 0 := by
      rw [Matrix.det_of_isUpperTriangular htri]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have := congrArg Matrix.det key
    rw [Matrix.det_mul, Matrix.det_mul, hdet0, mul_zero] at this
    exact (mul_eq_zero.1 this).resolve_right hdetP.ne_zero

end GelfondSarnak.Spectral
