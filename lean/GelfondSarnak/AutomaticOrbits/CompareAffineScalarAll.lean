import GelfondSarnak.AutomaticOrbits.CompareAffineScalarTypeII
import GelfondSarnak.Transfer.DefectInterfaces
import GelfondSarnak.Transfer.PolynomialJointArithmetic

/-!
# The scalar clause for affine inputs: `CmpScalarAffineBilinearStatement`

Paper, `b:z1-comparison`: "A single active scalar digit character in one base has the same bound
without subtraction." For affine `P`, the Type-I sums (`cmp_scalar_affine_typeI_sums`) and the
Type-II pair sums (`cmp_scalar_affine_typeII_pairs`) carry the carry-defect saving `X^{-c Γ_q(w)}`
and a fixed power error; the defect interfaces of `a:weight-transfer` turn them into the
Type-I and Type-II estimates with one saving `X^{-ρ}`, `ρ > 0` since `Γ_q(w) > 0`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators ComplexConjugate

namespace GelfondSarnak.AutomaticOrbits
open Polynomial Transfer Targets Parameters Local Filter PisotNumeration Automata Arithmetic

/-- Paper: `b:z1-comparison`, scalar clause, for affine inputs. -/
theorem cmpScalarAffineBilinear_holds : CmpScalarAffineBilinearStatement := by
  intro q hq wt hw0 hΓ P hPint hdeg hlc B₀ hB₀ k
  obtain ⟨c₁, Cm₁, X₁, hc₁, hCm₁, hI⟩ :=
    cmp_scalar_affine_typeI_sums q hq wt hw0 P hPint hdeg hlc B₀ hB₀ k
  obtain ⟨c₂, Cm₂, eta, X₂, hc₂, hCm₂, heta, _, hII⟩ :=
    cmp_scalar_affine_typeII_pairs q hq wt hw0 P hPint hdeg hlc B₀ hB₀ k
  have hΓ2 : carryDefect q wt ≤ 2 := carryDefect_le_two q wt
  let ρ₁ : ℝ := min c₁ ((1 / 2 : ℝ) / 2) * carryDefect q wt
  let ρ₂ : ℝ := min c₂ (eta / 2) / 2 * carryDefect q wt
  have hρ₁ : 0 < ρ₁ := mul_pos (lt_min hc₁ (by norm_num)) hΓ
  have hρ₂ : 0 < ρ₂ := mul_pos (div_pos (lt_min hc₂ (by positivity)) (by norm_num)) hΓ
  let ρ : ℝ := min (min ρ₁ ρ₂) (1 / 4)
  have hρ : 0 < ρ := lt_min (lt_min hρ₁ hρ₂) (by norm_num)
  have hρ1 : ρ ≤ ρ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hρ2 : ρ ≤ ρ₂ := (min_le_left _ _).trans (min_le_right _ _)
  let C : ℝ := max (max (Cm₁ + 8) ((Cm₂ + 4) + 1)) 1
  refine ⟨cmpAffineC, ρ, C, max (max X₁ X₂) 1, by norm_num [cmpAffineC],
    by norm_num [cmpAffineC], hρ, min_le_right _ _, le_max_right _ _, ?_⟩
  intro X hX b hb Q hQ
  have hX1 : 1 ≤ X := (le_max_right _ _).trans hX
  have hXI : X₁ ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hXII : X₂ ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans hX
  have hXpos : 0 < X := by linarith
  constructor
  · have hest := typeIEstimate_of_original_defect_sums (U := X ^ cmpAffineC)
      (cmpScalarSeq q wt P b Q) hX1 hc₁ (by norm_num : (0 : ℝ) < 1 / 2)
      (carryDefect_nonneg q wt) hΓ2 hCm₁ (by norm_num : (0 : ℝ) ≤ 8)
      (fun interval m hm hmU => hI X hXI b hb Q hQ interval m hm hmU)
    refine typeIEstimate_mono_original_parameters hXpos.le (by positivity) le_rfl
      (by positivity) ?_ (by linarith) ?_ hest
    · apply Real.rpow_le_rpow_of_exponent_le hX1
      have : -min c₁ ((1 / 2 : ℝ) / 2) * carryDefect q wt = -ρ₁ := by
        simp only [ρ₁]
        ring
      rw [this]
      linarith
    · exact (le_max_left _ _).trans (le_max_left _ _)
  · have hest := typeIIEstimate_of_original_defect_pairs (U := X ^ cmpAffineC)
      (cmpScalarSeq q wt P b Q) hX1 hc₂ heta (carryDefect_nonneg q wt) hΓ2 hCm₂
      (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (0 : ℝ) ≤ 1)
      (fun n => cmp_norm_scalarSeq_le q wt P b Q n)
      (fun _ M Y hM hY hMU hYU hXY hYX => hII X hXII b hb Q hQ M Y hM hY hMU hYU hXY hYX)
    refine typeIIEstimate_mono_original_parameters (by positivity) ?_ ?_ hest
    · apply Real.rpow_le_rpow_of_exponent_le hX1
      have : -(min c₂ (eta / 2) / 2) * carryDefect q wt = -ρ₂ := by
        simp only [ρ₂]
        ring
      rw [this]
      linarith
    · exact (le_max_right _ _).trans (le_max_left _ _)

end GelfondSarnak.AutomaticOrbits
