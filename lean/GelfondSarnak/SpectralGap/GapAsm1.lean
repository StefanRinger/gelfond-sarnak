import GelfondSarnak.SpectralGap.GapFamK

/-!
# Real coordinates for the final assembly

Paper: e:period-test (proof). The real maps `y ↦ P_s y + M^{-N} P_u X` in eigenvector
coordinates, the displacements along unstable and stable leaves between the base point
`z* + r y` and the points `w_n = z* + r (P_s + M^{-qn} P_u) y`, and the action of `M^{qn}` on
points near a periodic point.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.Spectral

open Matrix
open scoped BigOperators ComplexConjugate

variable {d : ℕ} (σ : Substitution (Fin d)) (hirr : IrreducibleIncidence σ)

/-- Stable coefficient. -/
def gapCS (α : GapRoot σ) : ℂ := if ‖(α : ℂ)‖ < 1 then 1 else 0

/-- Unstable coefficient `α^{-N}`. -/
def gapCU (N : ℕ) (α : GapRoot σ) : ℂ := if ‖(α : ℂ)‖ < 1 then 0 else ((α : ℂ) ^ N)⁻¹

theorem gapCS_conj (α : GapRoot σ) : gapCS σ (gapConjRoot α) = conj (gapCS σ α) := by
  simp only [gapCS, gapConjRoot_val, Complex.norm_conj]
  split_ifs <;> simp

theorem gapCU_conj (N : ℕ) (α : GapRoot σ) : gapCU σ N (gapConjRoot α) = conj (gapCU σ N α) := by
  simp only [gapCU, gapConjRoot_val, Complex.norm_conj]
  split_ifs <;> simp [map_inv₀, map_pow]

/-- The real vector with stable part `P_s y` and unstable part `M^{-N} P_u X`. -/
def gapRn (N : ℕ) (y X : Fin d → ℝ) : Fin d → ℝ :=
  gapRealOp hirr (gapCS σ) *ᵥ y + gapRealOp hirr (gapCU σ N) *ᵥ X

theorem gapXi_gapRn (N : ℕ) (y X : Fin d → ℝ) (α : GapRoot σ) :
    gapXi hirr α (gapOfReal (gapRn σ hirr N y X)) =
      if ‖(α : ℂ)‖ < 1 then gapXi hirr α (gapOfReal y)
      else ((α : ℂ) ^ N)⁻¹ * gapXi hirr α (gapOfReal X) := by
  rw [gapRn, gapOfReal_add, gapXi_add, gapXi_gapRealOp hirr _ (gapCS_conj σ),
    gapXi_gapRealOp hirr _ (gapCU_conj σ N)]
  simp only [gapCS, gapCU]
  split_ifs <;> ring

/-- The matrix `P_s + M^{-N} P_u`. -/
def gapAn (N : ℕ) : Matrix (Fin d) (Fin d) ℝ := gapRealOp hirr (gapCS σ + gapCU σ N)

theorem gapRealOp_add (c c' : GapRoot σ → ℂ) :
    gapRealOp hirr (c + c') = gapRealOp hirr c + gapRealOp hirr c' := by
  have hm : gapMult hirr (c + c') = gapMult hirr c + gapMult hirr c' := by
    simp only [gapMult]
    rw [← map_add]
    congr 1; funext α; simp [add_smul]
  ext i j
  simp only [gapRealOp, Matrix.add_apply, hm, LinearMap.add_apply, Pi.add_apply, Complex.add_re]

theorem gapAn_mulVec (N : ℕ) (y : Fin d → ℝ) : gapAn σ hirr N *ᵥ y = gapRn σ hirr N y y := by
  rw [gapAn, gapRn, gapRealOp_add, Matrix.add_mulVec]

include hirr in
theorem gap_root_ne_zero (hd : 2 ≤ d) (α : GapRoot σ) : (α : ℂ) ≠ 0 := by
  intro h
  exact gap_zero_not_mem σ hd hirr (h ▸ α.2)

theorem gapAn_isUnit (hd : 2 ≤ d) (N : ℕ) : IsUnit (gapAn σ hirr N) := by
  apply gapRealOp_isUnit
  · intro α; simp [gapCS_conj, gapCU_conj]
  · intro α
    simp only [Pi.add_apply, gapCS, gapCU]
    split_ifs
    · simp
    · simpa using pow_ne_zero N (gap_root_ne_zero σ hirr hd α)

theorem gapRn_minv (hd : 2 ≤ d) (N q : ℕ) (y X : Fin d → ℝ) :
    gapRn σ hirr N y (gapMinv σ hirr q *ᵥ X) = gapRn σ hirr (N + q) y X := by
  apply gapOfReal_injective
  apply gap_eq_of_xi hirr
  intro α
  rw [gapXi_gapRn, gapXi_gapRn, gapXi_gapMinv]
  split_ifs
  · rfl
  · rw [pow_add, mul_inv, mul_assoc]

theorem gapXi_incidence_gapRn (hd : 2 ≤ d) (N q : ℕ) (y X : Fin d → ℝ) (α : GapRoot σ) :
    gapXi hirr α (gapOfReal (gapRealIncidence σ ^ N *ᵥ gapRn σ hirr (N + q) y X)) =
      if ‖(α : ℂ)‖ < 1 then (α : ℂ) ^ N * gapXi hirr α (gapOfReal y)
      else gapXi hirr α (gapOfReal (gapMinv σ hirr q *ᵥ X)) := by
  rw [gapXi_incidence_pow, gapXi_gapRn, gapXi_gapMinv]
  have h0 := pow_ne_zero N (gap_root_ne_zero σ hirr hd α)
  split_ifs
  · rfl
  · rw [pow_add, mul_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]

/-- The action of `M^{qn}` near a point of period `q`. -/
theorem gap_iterate_near_periodic (q n : ℕ) (z : GapT d)
    (hz : (incidenceTorusAction σ)^[q] z = z) (v : Fin d → ℝ) :
    (incidenceTorusAction σ)^[q * n] (z + gapPi v) =
      z + gapPi (gapRealIncidence σ ^ (q * n) *ᵥ v) := by
  rw [← integerTorusHom_gapM_pow, map_add, integerTorusHom_gapPi, gapRealMat_gapM_pow,
    integerTorusHom_gapM_pow, Function.iterate_mul, Function.iterate_fixed hz]

include hirr in
theorem gap_xi_bound : ∃ Cξ : ℝ, 0 < Cξ ∧ ∀ (α : GapRoot σ) (y : Fin d → ℝ) (ε : ℝ),
    0 ≤ ε → (∀ i, |y i| ≤ ε) → ‖gapXi hirr α (gapOfReal y)‖ ≤ Cξ * ε := by
  refine ⟨∑ α : GapRoot σ, ∑ i : Fin d, ‖gapXi hirr α (Pi.single i 1)‖ + 1, by positivity,
    fun α y ε hε hy => ?_⟩
  have hdec : gapOfReal y = ∑ i, (y i : ℂ) • (Pi.single i 1 : Fin d → ℂ) := by
    funext j; simp [gapOfReal, Finset.sum_apply, Pi.single_apply]
  rw [hdec]
  have hsum : gapXi hirr α (∑ i, (y i : ℂ) • (Pi.single i 1 : Fin d → ℂ)) =
      ∑ i, (y i : ℂ) * gapXi hirr α (Pi.single i 1) := by
    simp only [gapXi, map_sum, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply,
      Finsupp.smul_apply, smul_eq_mul]
  rw [hsum]
  calc ‖∑ i, (y i : ℂ) * gapXi hirr α (Pi.single i 1)‖
      ≤ ∑ i, |y i| * ‖gapXi hirr α (Pi.single i 1)‖ :=
        (norm_sum_le _ _).trans (le_of_eq (by simp [norm_mul]))
    _ ≤ ∑ i, ε * ‖gapXi hirr α (Pi.single i 1)‖ :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hy i) (norm_nonneg _)
    _ = ε * ∑ i, ‖gapXi hirr α (Pi.single i 1)‖ := by rw [Finset.mul_sum]
    _ ≤ ε * (∑ α : GapRoot σ, ∑ i : Fin d, ‖gapXi hirr α (Pi.single i 1)‖ + 1) := by
        gcongr
        exact (Finset.single_le_sum (f := fun α : GapRoot σ =>
          ∑ i : Fin d, ‖gapXi hirr α (Pi.single i 1)‖) (fun _ _ => by positivity)
          (Finset.mem_univ α)).trans (le_add_of_nonneg_right zero_le_one)
    _ = _ := by ring

end GelfondSarnak.Spectral
