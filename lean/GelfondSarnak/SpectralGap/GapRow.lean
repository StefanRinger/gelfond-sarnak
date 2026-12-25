import GelfondSarnak.SpectralGap.GapFreq

/-!
# Integer rows are not periodic under the transposed incidence matrix

If `(Mᵀ)^p k = k` for an integer row `k` and `p > 0`, then pairing with the right eigenvector
`v_α` gives `(α^p - 1) (k ⬝ v_α) = 0`. Hyperbolicity gives `α^p ≠ 1`, so `k` pairs to zero
with the eigenvector basis, hence `k = 0`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open Matrix
open scoped BigOperators

variable {d : ℕ}

theorem gapRow_map_gapM (σ : Substitution (Fin d)) :
    (gapM σ).map (Int.cast : ℤ → ℂ) = complexIncidence σ := by
  ext i j; simp [gapM, complexIncidence]

theorem gapRow_map_pow (σ : Substitution (Fin d)) (p : ℕ) :
    (gapM σ ^ p).map (Int.cast : ℤ → ℂ) = complexIncidence σ ^ p := by
  have h := map_pow (Int.castRingHom ℂ).mapMatrix (gapM σ) p
  simp only [RingHom.mapMatrix_apply] at h
  rw [← gapRow_map_gapM σ]
  convert h using 2

theorem gapRow_pow_eigvec (σ : Substitution (Fin d)) (α : GapRoot σ) (p : ℕ) :
    complexIncidence σ ^ p *ᵥ gapEigvec σ α = (α : ℂ) ^ p • gapEigvec σ α := by
  induction p with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, gapEigvec_spec, smul_smul,
        pow_succ, mul_comm]

/-- Paper: e:invariant (no periodic frequency rows). A nonzero integer row is not periodic under the
transposed incidence matrix. -/
theorem gap_row_aperiodic {d : ℕ} (σ : Substitution (Fin d)) (hirr : IrreducibleIncidence σ)
    (hhyp : HyperbolicIncidence σ) (k : Fin d → ℤ) (hk : k ≠ 0) (p : ℕ) (hp : 0 < p) :
    ((gapM σ).transpose ^ p) *ᵥ k ≠ k := by
  intro h
  apply hk
  rw [← Matrix.transpose_pow, Matrix.mulVec_transpose] at h
  set kc : Fin d → ℂ := fun i => (k i : ℂ) with hkc
  have hc : kc ᵥ* (complexIncidence σ ^ p) = kc := by
    funext i
    have := RingHom.map_vecMul (Int.castRingHom ℂ) (gapM σ ^ p) k i
    rw [h] at this
    simp only [eq_intCast] at this
    rw [hkc]
    convert this.symm using 2
    · funext j; simp
    · rw [← gapRow_map_pow σ p]; rfl
  have hzero : ∀ α : GapRoot σ, kc ⬝ᵥ gapEigvec σ α = 0 := by
    intro α
    have e1 : kc ⬝ᵥ (complexIncidence σ ^ p *ᵥ gapEigvec σ α) = kc ⬝ᵥ gapEigvec σ α := by
      rw [Matrix.dotProduct_mulVec, hc]
    rw [gapRow_pow_eigvec, dotProduct_smul, smul_eq_mul] at e1
    have hne : (α : ℂ) ^ p ≠ 1 := by
      intro h1
      have h2 := congrArg norm h1
      rw [norm_pow, norm_one] at h2
      exact hhyp α α.2 ((pow_eq_one_iff_of_nonneg (norm_nonneg _) hp.ne').1 h2)
    have : ((α : ℂ) ^ p - 1) * (kc ⬝ᵥ gapEigvec σ α) = 0 := by linear_combination e1
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)
  funext i
  have hi := gap_dot_eq hirr kc (Pi.single i 1)
  simp only [hzero, mul_zero, Finset.sum_const_zero, dotProduct_single, mul_one] at hi
  simpa [hkc] using hi

end GelfondSarnak.Spectral
