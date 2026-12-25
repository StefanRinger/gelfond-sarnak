import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Orthogonality of the actual finite group average

The operator is the explicit uniform sum of the given unitary action.
Idempotence and symmetry are proved by finite reindexing. Consequently both
the group average and its centred complement have operator norm at most one.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

open scoped BigOperators InnerProductSpace

variable {G E : Type*} [Group G] [Fintype G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The actual uniform average of a finite unitary representation. -/
noncomputable def groupAverage (U : G →* E ≃ₗᵢ[ℂ] E) : E →L[ℂ] E :=
  (Fintype.card G : ℂ)⁻¹ • ∑ g, (U g).toLinearIsometry.toContinuousLinearMap

@[simp] theorem groupAverage_apply (U : G →* E ≃ₗᵢ[ℂ] E) (x : E) :
    groupAverage U x = (Fintype.card G : ℂ)⁻¹ • ∑ g, U g x := by
  simp [groupAverage]

/-- Paper: b:finite-window. Every vector in the range of the group
average is fixed by the represented group. -/
theorem groupAverage_action_invariant (U : G →* E ≃ₗᵢ[ℂ] E) (g : G) (x : E) :
    U g (groupAverage U x) = groupAverage U x := by
  classical
  simp only [groupAverage_apply, map_smul, map_sum]
  congr 1
  have h := Equiv.sum_comp (Equiv.mulLeft g) (fun h : G => U h x)
  simpa only [Equiv.coe_mulLeft, map_mul, LinearIsometryEquiv.coe_mul,
    Function.comp_apply] using h

/-- Paper: b:finite-window. The actual finite average is idempotent. -/
theorem groupAverage_idempotent (U : G →* E ≃ₗᵢ[ℂ] E) (x : E) :
    groupAverage U (groupAverage U x) = groupAverage U x := by
  classical
  have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [groupAverage_apply]
  simp only [groupAverage_action_invariant, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- Paper: b:finite-window. The inverse permutation of group elements
proves that the actual finite average is self-adjoint. -/
theorem groupAverage_selfAdjoint (U : G →* E ≃ₗᵢ[ℂ] E) (x y : E) :
    ⟪groupAverage U x, y⟫_ℂ = ⟪x, groupAverage U y⟫_ℂ := by
  classical
  simp only [groupAverage_apply, inner_smul_left, inner_smul_right,
    sum_inner, inner_sum]
  simp only [map_inv₀, map_natCast]
  congr 1
  calc
    (∑ g : G, ⟪U g x, y⟫_ℂ) = ∑ g : G, ⟪x, (U g).symm y⟫_ℂ := by
      apply Finset.sum_congr rfl
      intro g _
      exact (U g).inner_map_eq_flip x y
    _ = ∑ g : G, ⟪x, U g y⟫_ℂ := by
      have h := Equiv.sum_comp (Equiv.inv G) (fun g : G => ⟪x, U g y⟫_ℂ)
      change (∑ g : G, ⟪x, U (g⁻¹) y⟫_ℂ) = ∑ g : G, ⟪x, U g y⟫_ℂ at h
      simpa only [map_inv, LinearIsometryEquiv.coe_inv] using h

/-- Paper: b:finite-window. The averaged and centred parts are
orthogonal, for the explicit group average rather than an assumed projection. -/
theorem groupAverage_centered_orthogonal (U : G →* E ≃ₗᵢ[ℂ] E) (x : E) :
    ⟪x - groupAverage U x, groupAverage U x⟫_ℂ = 0 := by
  have h := groupAverage_selfAdjoint U x (groupAverage U x)
  rw [groupAverage_idempotent] at h
  rw [inner_sub_left, h, sub_self]

/-- Paper: b:finite-window. Exact Pythagoras identity for the finite
group average and its centred complement. -/
theorem groupAverage_pythagorean (U : G →* E ≃ₗᵢ[ℂ] E) (x : E) :
    ‖x - groupAverage U x‖ ^ 2 + ‖groupAverage U x‖ ^ 2 = ‖x‖ ^ 2 := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (x - groupAverage U x) (groupAverage U x) (groupAverage_centered_orthogonal U x)
  simpa only [sub_add_cancel, pow_two] using h.symm

/-- Paper: b:finite-window. Applying the actual average does not enlarge
the Hilbert norm of an input vector. -/
theorem groupAverage_norm_le (U : G →* E ≃ₗᵢ[ℂ] E) (x : E) :
    ‖groupAverage U x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  nlinarith [groupAverage_pythagorean U x, sq_nonneg ‖x - groupAverage U x‖]

/-- Paper: b:finite-window. Centring an input vector also has norm at
most one as an operator; no factor two is lost at this step. -/
theorem groupAverage_centered_norm_le (U : G →* E ≃ₗᵢ[ℂ] E) (x : E) :
    ‖x - groupAverage U x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  nlinarith [groupAverage_pythagorean U x, sq_nonneg ‖groupAverage U x‖]

/-- Paper: b:finite-window. Operator-norm form of the average bound. -/
theorem groupAverage_opNorm_le_one (U : G →* E ≃ₗᵢ[ℂ] E) :
    ‖groupAverage U‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simpa only [one_mul] using groupAverage_norm_le U x

/-- Paper: b:finite-window. Operator-norm form for the centred projector. -/
theorem groupAverage_centered_opNorm_le_one (U : G →* E ≃ₗᵢ[ℂ] E) :
    ‖ContinuousLinearMap.id ℂ E - groupAverage U‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simpa only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, one_mul]
    using groupAverage_centered_norm_le U x

end GelfondSarnak.Automata
