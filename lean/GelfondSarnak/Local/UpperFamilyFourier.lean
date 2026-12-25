module

public import GelfondSarnak.Local.UpperIterationModel

@[expose] public section

/-! # The same selected original stage laws retain their offset Fourier bounds -/

set_option autoImplicit false
noncomputable section
open Classical
namespace GelfondSarnak.Local
open Probability Drawing
namespace UpperIterationModel
variable {κ : Type*} (model : UpperIterationModel κ)

/-- Paper: original offset marginals in b:local-window. Every actual ordinary or padding direction
in the original kernel remains one selected original polynomial law, with a fixed monomial bound. -/
theorem family_selected (n : ℕ) (d : History model.DrawPool n) (u : History model.UniformPool n)
    (i : Fin (model.directions n)) :
    ∃ P : MvPolynomial (Fin model.vars) ℝ, ∃ hP : P.totalDegree ≤ model.degree - 1,
      model.family n d u i = selectedUpperLaw (model.drawLength_pos n) model.radix_ge
        (model.futureRadius n) (model.futureRadius_ge n) P hP ∧
      P.support.card ≤ (model.vars + model.degree) ^ model.degree := by
  obtain ⟨P,hP,hEq,_⟩ := allocatedUpperFamily_selected (model.assigned n)
    (model.drawLength_pos n) model.radix_ge (model.futureRadius n) (model.futureRadius_ge n)
    (fun pair => upperPrefixSlope (model.state n u) (model.current n) (model.copies n d pair.1)
      (model.polynomial pair.2) (model.modulus pair.2))
    (fun pair _ => upperPrefixSlope_degree (model.state n u) (model.current n) _ _ (model.polynomial_degree pair.2) _) i
  exact ⟨P,hP,hEq,support_card_le_degree_power model.degree_pos P hP⟩

/-- Paper: b:sp-inherit and original offset marginals in b:local-window. Each actual selected
direction retains exactly the Fourier domination used in the polynomial-image discrepancy theorem.
-/
theorem family_fourier (n : ℕ) (d : History model.DrawPool n) (u : History model.UniformPool n)
    (i : Fin (model.directions n)) :
    ∃ m : ℕ, m ≤ (model.vars + model.degree) ^ model.degree ∧
      ∀ H : Fin (model.drawLength n) → ℂ, ‖(model.family n d u i).complex H‖ ≤
        (upperRadius model.radix (model.futureRadius n) (model.degree - 1) ^ m)⁻¹ * linearPeak H := by
  obtain ⟨P,hP,hEq,hcard⟩ := model.family_selected n d u i
  refine ⟨P.support.card,hcard,?_⟩
  intro H
  rw [hEq]
  exact selectedUpperLaw_fourier (model.drawLength_pos n) model.radix_ge
    (model.futureRadius n) (model.futureRadius_ge n) P hP H

end UpperIterationModel
end GelfondSarnak.Local
