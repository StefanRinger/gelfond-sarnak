import GelfondSarnak.SpectralGap.GapPos

/-!
# Hilbert–Schmidt bookkeeping for the output map

Paper: e:operator. The Hilbert–Schmidt maps `O : ℓ² → F` of the operator lemma are given by
square-summable families of vectors `w`: the synthesis map `g ↦ ∑ g p • w p`. For finite
families of `ℓ²` vectors the squared Hilbert–Schmidt norm of a composition is a trace of Gram
matrices.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open scoped BigOperators ComplexConjugate InnerProductSpace Matrix

section Synthesis

variable {ι : Type*} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

omit [InnerProductSpace ℂ F] in
private theorem gapHS_summable_mul (w : ι → F) (hw : Summable fun p => ‖w p‖ ^ 2)
    (g : GapL2 ι) : Summable fun p => ‖g p‖ * ‖w p‖ := by
  refine Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_)
    (((gapL2_summable_sq g).add hw).div_const 2)
  nlinarith [sq_nonneg (‖g p‖ - ‖w p‖)]

private theorem gapHS_summable_norm (w : ι → F) (hw : Summable fun p => ‖w p‖ ^ 2)
    (g : GapL2 ι) : Summable fun p => ‖g p • w p‖ :=
  (gapHS_summable_mul w hw g).congr fun _ => (norm_smul _ _).symm

omit [InnerProductSpace ℂ F] in
private theorem gapHS_tsum_le (w : ι → F) (hw : Summable fun p => ‖w p‖ ^ 2) (g : GapL2 ι) :
    ∑' p, ‖g p‖ * ‖w p‖ ≤ Real.sqrt (∑' p, ‖w p‖ ^ 2) * ‖g‖ := by
  have h := gap_tsum_sq_le (fun p => ‖g p‖ * ‖w p‖) (fun p => ‖g p‖ ^ 2) (fun p => ‖w p‖ ^ 2)
    (fun p => by positivity) (fun p => by positivity) (fun _ => by ring_nf; exact le_refl _)
    (gapHS_summable_mul w hw g) (gapL2_summable_sq g) hw
  rw [← gapL2_norm_sq] at h
  have hS : 0 ≤ ∑' p, ‖w p‖ ^ 2 := tsum_nonneg fun p => by positivity
  have h0 : 0 ≤ ∑' p, ‖g p‖ * ‖w p‖ := tsum_nonneg fun p => by positivity
  have h1 : 0 ≤ Real.sqrt (∑' p, ‖w p‖ ^ 2) * ‖g‖ := by positivity
  refine (pow_le_pow_iff_left₀ h0 h1 two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt hS]
  linarith

variable [CompleteSpace F]

/-- The synthesis map of a square-summable family, as a linear map. -/
private def gapHS_synthLin (w : ι → F) (hw : Summable fun p => ‖w p‖ ^ 2) :
    GapL2 ι →ₗ[ℂ] F where
  toFun g := ∑' p, g p • w p
  map_add' f g := by
    simp only [lp.coeFn_add, Pi.add_apply, add_smul]
    exact ((gapHS_summable_norm w hw f).of_norm).tsum_add (gapHS_summable_norm w hw g).of_norm
  map_smul' c f := by
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul]
    exact ((gapHS_summable_norm w hw f).of_norm).tsum_const_smul c

/-- Paper: e:operator. A square-summable family `w` of vectors defines the bounded synthesis
map `O g = ∑ p, g p • w p` on `ℓ²` (a Hilbert–Schmidt map with `‖O‖ ≤ (∑ ‖w p‖²)^{1/2}`). -/
theorem gap_synthesis {ι : Type*} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (w : ι → F) (hw : Summable fun p => ‖w p‖ ^ 2) :
    ∃ O : GapL2 ι →L[ℂ] F, ∀ g : GapL2 ι, HasSum (fun p => g p • w p) (O g) := by
  refine ⟨(gapHS_synthLin w hw).mkContinuous (Real.sqrt (∑' p, ‖w p‖ ^ 2)) fun g => ?_,
    fun g => ((gapHS_summable_norm w hw g).of_norm).hasSum⟩
  refine (norm_tsum_le_tsum_norm (gapHS_summable_norm w hw g)).trans ?_
  simp only [norm_smul]
  exact gapHS_tsum_le w hw g

end Synthesis

section Trace

private theorem gapHS_inner_lp {κ : Type*} (x y : GapL2 κ) {c : ℂ}
    (h : HasSum (fun j => conj (x j) * y j) c) : ⟪x, y⟫_ℂ = c := by
  rw [lp.inner_eq_tsum, ← h.tsum_eq]
  congr 1; ext j; rw [RCLike.inner_apply']

private theorem gapHS_norm_sq_sum {κ : Type*} {d : ℕ} (c : Fin d → ℂ) (D : Fin d → GapL2 κ) :
    ((‖∑ i, c i • D i‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ i', conj (c i) * c i' * ⟪D i, D i'⟫_ℂ := by
  have h : ((‖∑ i, c i • D i‖ ^ 2 : ℝ) : ℂ) = ⟪∑ i, c i • D i, ∑ i, c i • D i⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [h, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [inner_smul_left, inner_smul_right]; ring

/-- Paper: e:operator. Hilbert–Schmidt bookkeeping: for the `ℓ²` families `a` and `Dv` with
Gram matrices `H` and `K`, the squared Hilbert–Schmidt norm of `∑ i (W a)_i ⊗ Dv_i` is
`tr (K W H Wᴴ)`. -/
theorem gap_hs_trace {ιH ιK : Type*} {d : ℕ} (a : Fin d → GapL2 ιH) (Dv : Fin d → GapL2 ιK)
    (H K W : Matrix (Fin d) (Fin d) ℂ)
    (hH : ∀ i i', HasSum (fun ι => a i ι * conj (a i' ι)) (H i i'))
    (hK : ∀ i i', HasSum (fun ι => conj (Dv i ι) * Dv i' ι) (K i i')) :
    HasSum (fun ι => ‖∑ i, (∑ k, W i k * a k ι) • Dv i‖ ^ 2) (Matrix.trace (K * W * H * Wᴴ)).re := by
  have hKi : ∀ i i', ⟪Dv i, Dv i'⟫_ℂ = K i i' := fun i i' => gapHS_inner_lp _ _ (hK i i')
  -- the coefficient Gram sums
  have hC : ∀ i i', HasSum (fun ι => conj (∑ k, W i k * a k ι) * ∑ k', W i' k' * a k' ι)
      ((W * H * Wᴴ) i' i) := by
    intro i i'
    have hs : HasSum (fun ι => ∑ k, ∑ k', conj (W i k) * W i' k' * (a k' ι * conj (a k ι)))
        (∑ k, ∑ k', conj (W i k) * W i' k' * H k' k) :=
      hasSum_sum fun k _ => hasSum_sum fun k' _ => (hH k' k).mul_left _
    convert hs using 1
    · ext ι
      rw [map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
      rw [map_mul]; ring
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
      rw [Complex.star_def]; ring
  have hT : HasSum (fun ι => ((‖∑ i, (∑ k, W i k * a k ι) • Dv i‖ ^ 2 : ℝ) : ℂ))
      (Matrix.trace (K * W * H * Wᴴ)) := by
    have hs : HasSum (fun ι => ∑ i, ∑ i', K i i' *
        (conj (∑ k, W i k * a k ι) * ∑ k', W i' k' * a k' ι))
        (∑ i, ∑ i', K i i' * (W * H * Wᴴ) i' i) :=
      hasSum_sum fun i _ => hasSum_sum fun i' _ => (hC i i').mul_left _
    convert hs using 1
    · ext ι
      rw [gapHS_norm_sq_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
      rw [hKi]; ring
    · rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc W]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have h := Complex.hasSum_re hT
  simp only [Complex.ofReal_re] at h
  exact h

end Trace

end GelfondSarnak.Spectral
