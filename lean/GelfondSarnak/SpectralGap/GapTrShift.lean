import GelfondSarnak.SpectralGap.GapPos

/-!
# Weighted partial reindexing on scalar `ℓ²`

Paper: e:transfer. The transfer operator of the periodic test is a norm-convergent sum of
elementary pieces `g ↦ (x ↦ w x * g (ψ x))`, where the weight `w` has modulus at most one and
`ψ` is injective on the support of `w`. Such a piece has operator norm at most one. We also
record the pointwise comparison of `ℓ²` norms used in the cone estimates.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open scoped BigOperators

section Reidx

variable {ι ι' : Type*}

/-- A weighted partial reindexing: the weight has modulus at most one and the index map is
injective on the support of the weight. -/
structure GapTrRe (ψ : ι → ι') (w : ι → ℂ) : Prop where
  norm_le : ∀ x, ‖w x‖ ≤ 1
  inj : ∀ x y, w x ≠ 0 → w y ≠ 0 → ψ x = ψ y → x = y

variable {ψ : ι → ι'} {w : ι → ℂ}

theorem GapTrRe.sum_le (h : GapTrRe ψ w) (g : GapL2 ι') (s : Finset ι) :
    ∑ x ∈ s, ‖w x * g (ψ x)‖ ^ 2 ≤ ‖g‖ ^ 2 := by
  classical
  calc ∑ x ∈ s, ‖w x * g (ψ x)‖ ^ 2
      ≤ ∑ x ∈ s.filter (fun x => w x ≠ 0), ‖g (ψ x)‖ ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun x _ => ?_
        split_ifs with hx
        · rw [norm_mul, mul_pow]
          have h1 := h.norm_le x
          have h2 : ‖w x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (w x)]
          nlinarith [sq_nonneg ‖g (ψ x)‖]
        · push Not at hx
          simp [hx]
    _ = ∑ y ∈ (s.filter (fun x => w x ≠ 0)).image ψ, ‖g y‖ ^ 2 := by
        rw [Finset.sum_image]
        intro x hx y hy hxy
        exact h.inj x y (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hy).2 hxy
    _ ≤ ∑' y, ‖g y‖ ^ 2 :=
        Summable.sum_le_tsum _ (fun _ _ => by positivity) (gapL2_summable_sq g)
    _ = ‖g‖ ^ 2 := (gapL2_norm_sq g).symm

theorem GapTrRe.summable_sq (h : GapTrRe ψ w) (g : GapL2 ι') :
    Summable fun x => ‖w x * g (ψ x)‖ ^ 2 :=
  summable_of_sum_le (fun x => by positivity) (h.sum_le g)

/-- The operator of a weighted partial reindexing. -/
def GapTrRe.op (h : GapTrRe ψ w) : GapL2 ι' →L[ℂ] GapL2 ι :=
  LinearMap.mkContinuous
    { toFun := fun g => gapL2mk (fun x => w x * g (ψ x)) (h.summable_sq g)
      map_add' := fun f g => gapL2_ext fun x => by simp [mul_add]
      map_smul' := fun c f => gapL2_ext fun x => by simp; ring }
    1 fun g => by
      rw [one_mul]
      apply gapL2_norm_le_of (norm_nonneg g)
      exact Real.tsum_le_of_sum_le (fun x => by positivity) (h.sum_le g)

theorem GapTrRe.op_apply (h : GapTrRe ψ w) (g : GapL2 ι') (x : ι) :
    h.op g x = w x * g (ψ x) := rfl

theorem GapTrRe.op_norm_le (h : GapTrRe ψ w) : ‖h.op‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

end Reidx

section Pointwise

variable {ι : Type*}

/-- Pointwise domination of `ℓ²` vectors gives domination of the norms. -/
theorem gapTr_norm_le_of_pointwise {u v : GapL2 ι} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x, ‖u x‖ ≤ r * ‖v x‖) : ‖u‖ ≤ r * ‖v‖ := by
  apply gapL2_norm_le_of (by positivity)
  rw [mul_pow, gapL2_norm_sq v, ← tsum_mul_left]
  refine (gapL2_summable_sq u).tsum_le_tsum (fun x => ?_) ((gapL2_summable_sq v).mul_left _)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h x) 2

/-- Pointwise lower bounds of `ℓ²` vectors give lower bounds of the norms. -/
theorem gapTr_le_norm_of_pointwise {u v : GapL2 ι} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x, r * ‖v x‖ ≤ ‖u x‖) : r * ‖v‖ ≤ ‖u‖ := by
  have h2 : (r * ‖v‖) ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [mul_pow, gapL2_norm_sq v, gapL2_norm_sq u, ← tsum_mul_left]
    refine ((gapL2_summable_sq v).mul_left _).tsum_le_tsum (fun x => ?_) (gapL2_summable_sq u)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (h x) 2
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 h2

end Pointwise

end GelfondSarnak.Spectral
