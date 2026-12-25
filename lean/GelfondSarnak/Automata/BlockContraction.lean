import GelfondSarnak.Automata.UnitaryGap
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Strict block contraction with actual outgoing data

Choices outside the comparison family may have arbitrary outgoing data.
The comparison family itself has one common outgoing row. Its left
quotients force a strict gap in the average over all input choices.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

variable {I T E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [StrictConvexSpace ℝ E] [FiniteDimensional ℝ E]

/-- The backward block action on the continuation rows, in the inverse
isometry convention used for the left-quotient equality case. -/
def blockRowAverage (U : I → E ≃ₗᵢ[ℝ] E) (outgoing : I → T) (row : T → E) : E :=
  (Fintype.card I : ℝ)⁻¹ • ∑ i, (U i).symm (row (outgoing i))

/-- Paper: b:finite-window. A genuine comparison family with common
outgoing data and no common fixed vector for its left quotients forces
a strict contraction of the entire backward block operator. -/
theorem blockRowAverage_strict_gap
    (U : I → E ≃ₗᵢ[ℝ] E) (outgoing : I → T) (P : Finset I)
    (hP : P.Nonempty) (target : T) (hout : ∀ i ∈ P, outgoing i = target)
    (hfix : ∀ x : E, (∀ i j : P, U i.val ((U j.val).symm x) = x) → x = 0) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ (row : T → E) (B : ℝ), 0 ≤ B →
      (∀ t, ‖row t‖ ≤ B) → ‖blockRowAverage U outgoing row‖ ≤ c * B := by
  letI : Nonempty P := ⟨⟨hP.choose, hP.choose_spec⟩⟩
  letI : Nonempty I := ⟨hP.choose⟩
  let UP : P → E ≃ₗᵢ[ℝ] E := fun i => U i.val
  obtain ⟨cP, hcP0, hcP1, hcP⟩ := inverseIsometryAverage_uniform_gap UP hfix
  have hcardP : (0 : ℝ) < P.card := by exact_mod_cast Finset.card_pos.mpr hP
  have hcardI : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hcard : (P.card : ℝ) + (Pᶜ.card : ℝ) = Fintype.card I := by
    exact_mod_cast Finset.card_add_card_compl P
  let c : ℝ := ((P.card : ℝ) * cP + (Pᶜ.card : ℝ)) / Fintype.card I
  have hc0 : 0 ≤ c := div_nonneg (by positivity) hcardI.le
  have hc1 : c < 1 := by
    apply (div_lt_one hcardI).mpr
    nlinarith
  refine ⟨c, hc0, hc1, ?_⟩
  intro row B hB hrow
  have hpart : ‖∑ i ∈ P, (U i).symm (row (outgoing i))‖ ≤ (P.card : ℝ) * cP * B := by
    have hmean := hcP (row target)
    have hmean' : (P.card : ℝ)⁻¹ * ‖∑ i ∈ P, (U i).symm (row target)‖ ≤ cP * B := by
      have h := hmean.trans (mul_le_mul_of_nonneg_left (hrow target) hcP0)
      simp only [inverseIsometryAverage, UP, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.sum_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, Fintype.card_coe, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hcardP.le)] at h
      have hsumP' : (∑ i : P, (U i.val).symm (row target)) =
          ∑ i ∈ P, (U i).symm (row target) :=
        Finset.sum_coe_sort P (fun i : I => (U i).symm (row target))
      rw [hsumP'] at h
      exact h
    have hsum : (∑ i ∈ P, (U i).symm (row (outgoing i))) =
        ∑ i ∈ P, (U i).symm (row target) :=
      Finset.sum_congr rfl fun i hi => by rw [hout i hi]
    rw [hsum]
    have h := mul_le_mul_of_nonneg_left hmean' hcardP.le
    simpa only [← mul_assoc, mul_inv_cancel₀ hcardP.ne', one_mul] using h
  have hrest : ‖∑ i ∈ Pᶜ, (U i).symm (row (outgoing i))‖ ≤ (Pᶜ.card : ℝ) * B := by
    calc
      _ ≤ ∑ i ∈ Pᶜ, ‖(U i).symm (row (outgoing i))‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Pᶜ, B := Finset.sum_le_sum fun i _ => by simpa using hrow (outgoing i)
      _ = _ := by simp
  have htotal : ‖∑ i, (U i).symm (row (outgoing i))‖ ≤
      ((P.card : ℝ) * cP + (Pᶜ.card : ℝ)) * B := by
    rw [← Finset.sum_add_sum_compl P]
    exact (norm_add_le _ _).trans ((add_le_add hpart hrest).trans_eq (by ring))
  calc
    ‖blockRowAverage U outgoing row‖ = (Fintype.card I : ℝ)⁻¹ *
        ‖∑ i, (U i).symm (row (outgoing i))‖ := by
      simp only [blockRowAverage, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hcardI.le)]
    _ ≤ (Fintype.card I : ℝ)⁻¹ * (((P.card : ℝ) * cP + (Pᶜ.card : ℝ)) * B) :=
      mul_le_mul_of_nonneg_left htotal (inv_nonneg.mpr hcardI.le)
    _ = c * B := by simp only [c, div_eq_mul_inv]; ring

end
end GelfondSarnak.Automata
