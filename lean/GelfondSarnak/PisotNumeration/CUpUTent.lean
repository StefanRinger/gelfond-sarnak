import GelfondSarnak.PisotNumeration.CUpULeafExp
import GelfondSarnak.PisotNumeration.CUpUClaim

/-!
# The leaf tent laws of c:upper-tree

Paper: c:tent-draw. The tent law of `cup_tent_draw` for a list of slope coefficients, as a
total function of the list (the uniform law when `Q < 2`), with its displacement and
domination properties; and the slope polynomials of a leaf.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Parameters GelfondSarnak.Targets GelfondSarnak.Drawing Filter Polynomial
open scoped BigOperators
open Classical

/-- The tent law of a coefficient list. -/
def cupUTent {b' B : ℕ} (hB : 0 < B) (Q U : ℝ) (s : ℕ) (c : Fin b' → ℝ) : FiniteLaw (Fin B) :=
  if h : 2 ≤ Q ∧ 1 ≤ U then
    Classical.choose (Classical.choose_spec
      (cup_tent_draw (k := 0) (s := s) hB h.1 h.2 c (fun _ _ => 0) (by simp)))
  else
    haveI : Nonempty (Fin B) := ⟨⟨0, hB⟩⟩
    FiniteLaw.uniform (Fin B)

/-- Paper: c:tent-draw. Displacement of every listed coefficient and domination. -/
theorem cupUTent_spec {b' B : ℕ} (hB : 0 < B) {Q U : ℝ} (s : ℕ) (c : Fin b' → ℝ)
    (hQ : 2 ≤ Q) (hU : 1 ≤ U) :
    (∀ p p' : Fin B, (cupUTent hB Q U s c).weight p ≠ 0 → (cupUTent hB Q U s c).weight p' ≠ 0 →
      ∀ j, circleNorm (((p.val : ℝ) - p'.val) * c j) ≤ 2 * cupLeafRadius Q U s) ∧
    ∀ H : Fin B → ℂ, ‖(cupUTent hB Q U s c).complex H‖ ≤
      (cupLeafRadius Q U s ^ b')⁻¹ * linearPeak H := by
  have h : 2 ≤ Q ∧ 1 ≤ U := ⟨hQ, hU⟩
  have hspec := Classical.choose_spec (Classical.choose_spec
      (cup_tent_draw (k := 0) (s := s) hB h.1 h.2 c (fun _ _ => 0) (by simp)))
  unfold cupUTent
  rw [dif_pos h]
  refine ⟨fun p p' hp hp' => (hspec.2.2.1 p p' (lt_of_le_of_ne (FiniteLaw.nonneg _ _) hp.symm)
    (lt_of_le_of_ne (FiniteLaw.nonneg _ _) hp'.symm)).1, hspec.2.2.2⟩

/-- Paper: c:tent-draw. The uniform law is dominated by the linear peak with loss one. -/
theorem cupU_uniform_dom {B : ℕ} (hB : 0 < B) (H : Fin B → ℂ) :
    haveI : Nonempty (Fin B) := ⟨⟨0, hB⟩⟩
    ‖(FiniteLaw.uniform (Fin B)).complex H‖ ≤ linearPeak H := by
  haveI : Nonempty (Fin B) := ⟨⟨0, hB⟩⟩
  have h0 : (FiniteLaw.uniform (Fin B)).complex H = linearSampleMean H 0 := by
    rw [FiniteLaw.uniform_complex]
    unfold linearSampleMean sampleMean
    simp
  rw [h0]
  exact le_ciSup (linearSampleMean_bounded H) (0 : ℝ)

end GelfondSarnak.PisotNumeration
