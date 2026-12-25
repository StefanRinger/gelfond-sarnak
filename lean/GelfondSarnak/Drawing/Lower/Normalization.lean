module

public import GelfondSarnak.Drawing.Upper.Law

@[expose] public section

/-! Passing from an original unweighted support event to the normalized law. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Drawing
noncomputable section
open Classical

/-- The probability of a finite event under the uniform law is its exact normalized cardinality. -/
theorem uniform_event_eq_card {W : ℕ} [NeZero W] (S : Fin W → Prop) :
    (FiniteLaw.uniform (Fin W)).real (fun p => if S p then 1 else 0) =
      (((Finset.univ : Finset (Fin W)).filter S).card : ℝ) / (W : ℝ) := by
  rw [FiniteLaw.uniform_real]
  simp only [Fintype.card_fin]
  rw [← Finset.sum_filter]
  simp [div_eq_mul_inv, mul_comm]

/-- Paper: b:sp-lowerdraw. Only the original joint event is used before normalization. -/
theorem normalizedLaw_supported_event_le {W : ℕ} [NeZero W]
    (w : Fin W → ℝ) (hw : ∀ p, 0 ≤ w p) (hpos : 0 < ∑ p, w p)
    (hwone : ∀ p, w p ≤ 1) (support event : Fin W → Prop)
    (hsupport : ∀ p, w p ≠ 0 → support p) {ρ : ℝ}
    (hρ : 0 < ρ) (hmean : ρ ≤ weightMean w) :
    (normalizedLaw w hw hpos).real (fun p => if event p then 1 else 0) ≤
      (FiniteLaw.uniform (Fin W)).real (fun p => if support p ∧ event p then 1 else 0) / ρ := by
  let E := (Finset.univ : Finset (Fin W)).filter (fun p => support p ∧ event p)
  have heq : (normalizedLaw w hw hpos).real (fun p => if event p then 1 else 0) =
      ∑ p ∈ E, (normalizedLaw w hw hpos).weight p := by
    simp only [FiniteLaw.real, E, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hs : support p
    · by_cases he : event p <;> simp [hs, he]
    · have hzero : w p = 0 := by
        by_contra h
        exact hs (hsupport p h)
      simp [normalizedLaw_weight, hzero, hs]
  rw [heq]
  calc
    _ ≤ ((E.card : ℝ) / W) / ρ :=
      normalizedLaw_event_le (NeZero.pos W) w hw hpos hwone E hρ hmean
    _ = _ := by
      simp only [FiniteLaw.uniform_real, Fintype.card_fin]
      rw [← Finset.sum_filter]
      simp [E, div_eq_mul_inv, mul_comm]

end
end GelfondSarnak.Drawing
