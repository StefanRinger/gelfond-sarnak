import GelfondSarnak.Morphic.ReturnTrace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Powers of Pisot numbers

Paper, end of subsection d:returns: the recoding passes to a power `σ^k` ("possible by
idempotence", "A power to obtain a prolongable letter preserves (d:recoded-length)"), whose Perron
value is `Λ^k`. A positive power of a Pisot number is Pisot: the conjugates of `Λ^k` are `k`-th
powers of conjugates of `Λ`.

The proof uses the matrix `L` of multiplication by `Λ` on `ℚ(Λ)`: its characteristic polynomial is
`f_Λ`, the characteristic polynomial of `L^k` vanishes at `Λ^k`, and every complex root of
`det(X − A^k)` is a `k`-th power of a root of `det(X − A)` (factor `X^k − z`).

* `IsPisot.pow`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Polynomial

/-- Every complex root of the characteristic polynomial of `A^k` (`k ≥ 1`) is the `k`-th power of a
root of the characteristic polynomial of `A`. -/
theorem exists_root_charpoly_pow {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : (A ^ k).charpoly.IsRoot z) :
    ∃ w : ℂ, A.charpoly.IsRoot w ∧ w ^ k = z := by
  set q : ℂ[X] := X ^ k - C z with hq
  have hqm : q.Monic := monic_X_pow_sub_C z (by omega)
  have hsplit : q = (q.roots.map fun ζ => X - C ζ).prod :=
    (IsAlgClosed.splits q).eq_prod_roots_of_monic hqm
  have hdet0 : (aeval A q).det = 0 := by
    have h1 : aeval A q = -(Matrix.scalar n z - A ^ k) := by
      rw [hq, map_sub, map_pow, aeval_X, aeval_C, Matrix.algebraMap_eq_diagonal]
      simp [Matrix.scalar_apply]
    rw [h1, Matrix.det_neg, ← Matrix.eval_charpoly, hz.eq_zero, mul_zero]
  set φd : ℂ[X] →* ℂ :=
    (Matrix.detMonoidHom : Matrix n n ℂ →* ℂ).comp
      ((aeval A : ℂ[X] →ₐ[ℂ] Matrix n n ℂ) : ℂ[X] →+* Matrix n n ℂ).toMonoidHom with hφd
  have hφq : φd q = 0 := hdet0
  rw [hsplit, map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map] at hφq
  obtain ⟨ζ, hζ, hζ0⟩ := Multiset.mem_map.mp hφq
  have hζ0' : (aeval A (X - C ζ)).det = 0 := hζ0
  refine ⟨ζ, ?_, ?_⟩
  · have h2 : aeval A (X - C ζ) = -(Matrix.scalar n ζ - A) := by
      rw [map_sub, aeval_X, aeval_C, Matrix.algebraMap_eq_diagonal]
      simp [Matrix.scalar_apply]
    rw [h2, Matrix.det_neg, mul_eq_zero] at hζ0'
    rw [IsRoot, Matrix.eval_charpoly]
    rcases hζ0' with h | h
    · exact absurd h (pow_ne_zero _ (by norm_num))
    · exact h
  · have := (mem_roots hqm.ne_zero).mp hζ
    rw [hq, IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at this
    exact this

/-- A positive power of a Pisot number is Pisot. -/
theorem IsPisot.pow {Λ : ℝ} (hP : IsPisot Λ) {k : ℕ} (hk : 1 ≤ k) : IsPisot (Λ ^ k) := by
  obtain ⟨hint, hΛ1, hsmall⟩ := hP
  refine ⟨hint.pow k, one_lt_pow₀ hΛ1 (by omega), fun z hz hne => ?_⟩
  have hintQ : IsIntegral ℚ Λ := hint.tower_top
  set pb := IntermediateField.adjoin.powerBasis hintQ with hpb
  set L := Algebra.leftMulMatrix pb.basis pb.gen with hL
  have hLchar : L.charpoly = minpoly ℚ Λ := by
    rw [hL, charpoly_leftMulMatrix, hpb, IntermediateField.adjoin.powerBasis_gen,
      IntermediateField.minpoly_gen]
  set G := (L ^ k).charpoly with hG
  -- `G(Λ^k) = 0`
  have hGgen : aeval (pb.gen ^ k) G = 0 := by
    apply Algebra.leftMulMatrix_injective pb.basis
    rw [map_zero, ← aeval_algHom_apply, map_pow, ← hL]
    exact Matrix.aeval_self_charpoly _
  have hGΛ : aeval (Λ ^ k) G = 0 := by
    have h := congrArg (algebraMap (IntermediateField.adjoin ℚ {Λ}) ℝ) hGgen
    rw [map_zero, ← aeval_algebraMap_apply, map_pow, hpb,
      IntermediateField.adjoin.powerBasis_gen, IntermediateField.AdjoinSimple.algebraMap_gen] at h
    exact h
  have hdvd : minpoly ℚ (Λ ^ k) ∣ G := minpoly.dvd ℚ (Λ ^ k) hGΛ
  have hQk : minpoly ℚ (Λ ^ k) = (minpoly ℤ (Λ ^ k)).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (hint.pow k)
  have hQ : minpoly ℚ Λ = (minpoly ℤ Λ).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
  -- `z` is a root of `det(X − L^k)` over `ℂ`
  have hzG : (((L.map (algebraMap ℚ ℂ)) ^ k).charpoly).IsRoot z := by
    rw [← Matrix.map_pow, Matrix.charpoly_map, ← hG, IsRoot, eval_map_algebraMap]
    obtain ⟨g, hg⟩ := hdvd
    rw [hg, map_mul]
    have : aeval z (minpoly ℚ (Λ ^ k)) = 0 := by
      rw [hQk, aeval_map_algebraMap]
      exact hz
    rw [this, zero_mul]
  obtain ⟨w, hw, hwk⟩ := exists_root_charpoly_pow _ hk hzG
  have hwroot : aeval w (minpoly ℤ Λ) = 0 := by
    rw [Matrix.charpoly_map, hLchar, IsRoot, eval_map_algebraMap, hQ,
      aeval_map_algebraMap] at hw
    exact hw
  have hwΛ : w ≠ (Λ : ℂ) := by
    rintro rfl
    apply hne
    rw [← hwk]
    push_cast
    rfl
  have hw1 := hsmall w hwroot hwΛ
  rw [← hwk, norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hw1 (by omega)

end

end GelfondSarnak.Morphic
