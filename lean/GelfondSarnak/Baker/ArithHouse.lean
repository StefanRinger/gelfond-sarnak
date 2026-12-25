import GelfondSarnak.Baker.Plan

/-!
# House and denominator against the Weil height

Paper: `cllt:sparse`, eq. `cllt:jointbaker`. Cijsouw–Waldschmidt, Compositio Math. 34 (1977),
§2, the size estimates for algebraic numbers (`house`, `den` bounded by `exp h`), here in terms
of Mathlib's multiplicative height `mulHeight₁` (unnormalized, relative to `K`).

* every complex embedding satisfies `‖σ x‖ ≤ mulHeight₁ x` (one factor of the archimedean
  product);
* Mathlib's `NumberField.exists_nat_le_mulHeight₁` gives a denominator `D ≤ mulHeight₁ x`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Baker

open NumberField Height

/-- The house is bounded by the multiplicative height. -/
theorem norm_embedding_le_mulHeight₁ {K : Type*} [Field K] [NumberField K] (x : K)
    (σ : K →+* ℂ) : ‖σ x‖ ≤ mulHeight₁ x := by
  classical
  rw [NumberField.mulHeight₁_eq]
  set v : InfinitePlace K := InfinitePlace.mk σ
  have hv : v x = ‖σ x‖ := InfinitePlace.apply σ x
  have h1 : ‖σ x‖ ≤ max (v x) 1 := hv ▸ le_max_left _ _
  have h2 : max (v x) 1 ≤ max (v x) 1 ^ v.mult :=
    le_self_pow₀ (le_max_right _ _) InfinitePlace.mult_ne_zero
  have h3 : max (v x) 1 ^ v.mult ≤ ∏ w : InfinitePlace K, max (w x) 1 ^ w.mult := by
    have := Finset.prod_le_prod_of_subset_of_one_le₀
      (f := fun w : InfinitePlace K => max (w x) 1 ^ w.mult)
      (Finset.singleton_subset_iff.mpr (Finset.mem_univ v))
      (fun w _ => pow_nonneg (le_trans zero_le_one (le_max_right _ _)) _)
      (fun w _ _ => one_le_pow₀ (le_max_right _ _))
    simpa using this
  have h4 : 1 ≤ ∏ᶠ w : FinitePlace K, max (w x) 1 := one_le_finprod fun w => le_max_right _ _
  have h5 : 0 ≤ ∏ w : InfinitePlace K, max (w x) 1 ^ w.mult :=
    Finset.prod_nonneg fun w _ => pow_nonneg (le_trans zero_le_one (le_max_right _ _)) _
  calc ‖σ x‖ ≤ ∏ w : InfinitePlace K, max (w x) 1 ^ w.mult := h1.trans (h2.trans h3)
    _ = (∏ w : InfinitePlace K, max (w x) 1 ^ w.mult) * 1 := (mul_one _).symm
    _ ≤ (∏ w : InfinitePlace K, max (w x) 1 ^ w.mult) * ∏ᶠ w : FinitePlace K, max (w x) 1 :=
      mul_le_mul_of_nonneg_left h4 h5

/-- **House and denominator** (proof of `HouseDenominatorHeightStatement`). -/
theorem houseDenominatorHeight : HouseDenominatorHeightStatement := by
  intro K _ x
  refine ⟨fun σ => norm_embedding_le_mulHeight₁ x σ, ?_⟩
  obtain ⟨n, hn, hle, hint⟩ := NumberField.exists_nat_le_mulHeight₁ x
  exact ⟨n, Nat.one_le_iff_ne_zero.mpr hn, hle, hint⟩

end GelfondSarnak.Baker
