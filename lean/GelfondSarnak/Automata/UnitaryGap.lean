import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A strict gap from left quotients of isometries

The geometric step of the centred automaton argument works in every finite dimensional strictly
convex real normed space. Complex unitary representations can be restricted to real scalars. The
inverse average is used because its equality case is controlled by the left quotients, in the order
occurring in the paper's vertex argument.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

open scoped BigOperators

private theorem sum_univ_split_pair {J V : Type*} [Fintype J] [DecidableEq J]
    [AddCommMonoid V] (f : J → V) {i j : J} (hji : j ≠ i) :
    (∑ k, f k) = (f i + f j) + ∑ k ∈ (Finset.univ.erase i).erase j, f k := by
  calc
    _ = f i + ∑ k ∈ Finset.univ.erase i, f k :=
      (Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)).symm
    _ = f i + (f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k) := by
      rw [Finset.add_sum_erase (Finset.univ.erase i) f
        (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]
    _ = _ := by rw [add_assoc]

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [StrictConvexSpace ℝ E]

/-- Paper: b:finite-window. Two unequal summands of equal norm force a
strict triangle inequality for the complete finite sum. -/
theorem norm_sum_lt_sum_norm_of_pair (z : I → E) {i j : I}
    (hnorm : ‖z i‖ = ‖z j‖) (hne : z i ≠ z j) :
    ‖∑ k, z k‖ < ∑ k, ‖z k‖ := by
  classical
  have hji : j ≠ i := by
    intro h
    exact hne (congrArg z h.symm)
  have hpair : ‖z i + z j‖ < ‖z i‖ + ‖z j‖ := by
    by_contra h
    have heq : ‖z i + z j‖ = ‖z i‖ + ‖z j‖ :=
      le_antisymm (norm_add_le _ _) (le_of_not_gt h)
    exact hne (eq_of_norm_eq_of_norm_add_eq hnorm heq)
  calc
    ‖∑ k, z k‖ = ‖(z i + z j) + ∑ k ∈ (Finset.univ.erase i).erase j, z k‖ :=
      congrArg norm (sum_univ_split_pair z hji)
    _ ≤ ‖z i + z j‖ + ‖∑ k ∈ (Finset.univ.erase i).erase j, z k‖ := norm_add_le _ _
    _ < (‖z i‖ + ‖z j‖) + ∑ k ∈ (Finset.univ.erase i).erase j, ‖z k‖ :=
      add_lt_add_of_lt_of_le hpair (norm_sum_le _ _)
    _ = ∑ k, ‖z k‖ := (sum_univ_split_pair (fun k : I => ‖z k‖) hji).symm

/-- The uniformly weighted average of the inverse isometries. -/
noncomputable def inverseIsometryAverage (U : I → E ≃ₗᵢ[ℝ] E) : E →L[ℝ] E :=
  (Fintype.card I : ℝ)⁻¹ • ∑ i, (U i).symm.toLinearIsometry.toContinuousLinearMap

/-- Paper: b:finite-window. If the left quotients have no common nonzero
fixed vector, the inverse average strictly contracts every nonzero vector. -/
theorem inverseIsometryAverage_strict [Nonempty I]
    (U : I → E ≃ₗᵢ[ℝ] E)
    (hfix : ∀ x : E, (∀ i j, U i ((U j).symm x) = x) → x = 0)
    {x : E} (hx : x ≠ 0) : ‖inverseIsometryAverage U x‖ < ‖x‖ := by
  classical
  obtain ⟨i, j, hij⟩ : ∃ i j, (U i).symm x ≠ (U j).symm x := by
    by_contra! h
    apply hx
    apply hfix x
    intro i j
    rw [← h i j, (U i).apply_symm_apply]
  have hstrict := norm_sum_lt_sum_norm_of_pair (fun k => (U k).symm x)
    (by simp) hij
  have hc : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hsum : ‖∑ k, (U k).symm x‖ < (Fintype.card I : ℝ) * ‖x‖ := by
    simpa only [LinearIsometryEquiv.norm_map, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] using hstrict
  calc
    ‖inverseIsometryAverage U x‖ = (Fintype.card I : ℝ)⁻¹ * ‖∑ k, (U k).symm x‖ := by
      simp [inverseIsometryAverage, ContinuousLinearMap.sum_apply, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg hc.le]
    _ < (Fintype.card I : ℝ)⁻¹ * ((Fintype.card I : ℝ) * ‖x‖) :=
      mul_lt_mul_of_pos_left hsum (inv_pos.mpr hc)
    _ = ‖x‖ := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

/-- Paper: b:finite-window. Compactness upgrades the strict equality-case
argument to one uniform contraction factor. -/
theorem inverseIsometryAverage_uniform_gap [Nonempty I] [FiniteDimensional ℝ E]
    (U : I → E ≃ₗᵢ[ℝ] E)
    (hfix : ∀ x : E, (∀ i j, U i ((U j).symm x) = x) → x = 0) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ x : E, ‖inverseIsometryAverage U x‖ ≤ c * ‖x‖ := by
  have hcont : Continuous fun x : E => ‖inverseIsometryAverage U x‖ :=
    (inverseIsometryAverage U).continuous.norm
  obtain ⟨r, hr, hbound⟩ :=
    (isCompact_sphere (0 : E) 1).exists_forall_le'
      hcont.neg.continuousOn (a := -1) (by
        intro x hx
        have hnorm : ‖x‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hx
        have hx0 : x ≠ 0 := by intro h; simp [h] at hnorm
        have hs := inverseIsometryAverage_strict U hfix hx0
        change -1 < -‖inverseIsometryAverage U x‖
        linarith)
  refine ⟨max 0 (-r), le_max_left _ _, max_lt (by norm_num) (by linarith), ?_⟩
  intro x
  by_cases hx : x = 0
  · simp [hx]
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy : ‖(‖x‖⁻¹ : ℝ) • x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le),
      inv_mul_cancel₀ hn.ne']
  have hb : ‖inverseIsometryAverage U ((‖x‖⁻¹ : ℝ) • x)‖ ≤ max 0 (-r) := by
    have hb' := hbound _ (by simpa only [Metric.mem_sphere, dist_zero_right] using hy)
    change r ≤ -‖inverseIsometryAverage U ((‖x‖⁻¹ : ℝ) • x)‖ at hb'
    have hm : -r ≤ max 0 (-r) := le_max_right _ _
    linarith
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le)] at hb
  calc
    ‖inverseIsometryAverage U x‖ = ‖x‖ * (‖x‖⁻¹ * ‖inverseIsometryAverage U x‖) := by
      rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
    _ ≤ ‖x‖ * max 0 (-r) := mul_le_mul_of_nonneg_left hb hn.le
    _ = max 0 (-r) * ‖x‖ := mul_comm _ _

end GelfondSarnak.Automata
