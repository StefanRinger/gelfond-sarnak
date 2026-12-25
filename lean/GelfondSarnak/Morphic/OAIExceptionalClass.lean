import GelfondSarnak.Morphic.OAIExceptionalNumerics
import GelfondSarnak.MorphicInputs.OAIMassProof

/-!
# OAI Lemma 13.7 in final form

OAI, Lemma 13.7: "... Then their total absolute contribution ... is `O(exp(−B^{1+ε/2}))`."

`exceptional_class_small` combines the class bound `sum_class_le` with its numerics
`class_bound_small`: for large `B`, every admissible divisor family, and every class of closed
lines of length `ℓ = 2⌊B⌋` whose members supply `K ≥ B^{2ε}` triangular tests (of logarithmic
size `M ≤ C B log B`) from at most `exp(C B log² B)` descriptions,
`∑_{ε,e ∈ class} E kerMaj ≤ exp(−B^{1+ε/2})`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs Classical Filter
open scoped BigOperators

/-- The label-size bound of an admissible family: `J = ⌈C₀ log B⌉`. -/
def oaiJ (C₀ B : ℝ) : ℕ := (⌈C₀ * Real.log B⌉).toNat

theorem labelsOK_of_admissible {B τ C₀ H : ℝ} {D : Finset ℕ} (hD : IsAdmissibleFamily B τ C₀ H D) :
    LabelsOK B D (oaiJ C₀ B) := fun d hd => by
  obtain ⟨-, -, hDp⟩ := hD
  obtain ⟨hsq, hS, -, -, -, hcard⟩ := hDp d hd
  exact ⟨hsq, fun p hp => hS p hp, by unfold oaiJ; omega⟩

theorem oaiJ_le {C₀ B : ℝ} (hC₀ : 0 ≤ C₀) (hB : 1 ≤ B) :
    (oaiJ C₀ B : ℝ) ≤ C₀ * Real.log B + 1 := by
  have h0 : 0 ≤ ⌈C₀ * Real.log B⌉ := Int.ceil_nonneg (mul_nonneg hC₀ (Real.log_nonneg hB))
  have h1 : ((oaiJ C₀ B : ℕ) : ℤ) = ⌈C₀ * Real.log B⌉ := by
    unfold oaiJ; exact Int.toNat_of_nonneg h0
  have h2 : (oaiJ C₀ B : ℝ) = ((⌈C₀ * Real.log B⌉ : ℤ) : ℝ) := by exact_mod_cast h1
  rw [h2]
  exact (Int.ceil_lt_add_one _).le

/-- OAI Lemma 13.7: exceptional classes of closed lines have total absolute contribution at
most `exp(−B^{1+ε/2})`. -/
theorem exceptional_class_small (h : ℕ) (τ C₀ C : ℝ) (hC₀ : 1 ≤ C₀) (hC : 1 ≤ C) :
    ∀ᶠ B : ℝ in atTop, ∀ (H : ℝ) (D : Finset ℕ), IsAdmissibleFamily B τ C₀ H D →
      ∀ (Cls : (Fin (oaiEll B) → Bool) → (Fin (oaiEll B) → D) → Prop) (K : ℕ) (M : ℝ)
        {ι : ℕ → Type} (Δ : (Fin (oaiEll B) → Bool) → (r : ℕ) →
          (Fin (oaiEll B) → Finset (Fin r)) → Finset (ι r))
        (tests : (Fin (oaiEll B) → Bool) → (r : ℕ) → (Fin (oaiEll B) → Finset (Fin r)) → ι r →
          ℕ → OAITest r) (Dmax : ℕ),
        0 ≤ M → M ≤ C * B * Real.log B → B ^ (2 * oaiEps) ≤ K →
        (Dmax : ℝ) ≤ Real.exp (C * B * Real.log B ^ 2) →
        (∀ ε r s, ∀ δ ∈ Δ ε r s, OAITest.Triangular (tests ε r s δ) K B M) →
        (∀ ε r s, (Δ ε r s).card ≤ Dmax) →
        (∀ ε e, Cls ε e → ∃ δ ∈ Δ ε (tupR (labTup e)) (tupShape (labTup e)),
          ∀ j < K, (tests ε (tupR (labTup e)) (tupShape (labTup e)) δ j).Holds
            (tupF (labTup e))) →
        ∑ ε : Fin (oaiEll B) → Bool, ∑ e : Fin (oaiEll B) → D, tInd (Cls ε e) *
          resAvg B (kerMaj B (oaiEll B) (extLab e) (pathOff h (extSgn ε) (extLab e))) ≤
        Real.exp (-B ^ (1 + oaiEps / 2)) := by
  set C' := C + 2 * C₀ with hC'
  have hC'1 : 1 ≤ C' := by simp only [C']; linarith
  filter_upwards [class_bound_small C' hC'1, coreMass_ge, eventually_ge_atTop (Real.exp 1)]
    with B hnum hcore hBe
  intro H D hD Cls K M ι Δ tests Dmax hM0 hM hK hDmax htri hΔ hcls
  have hB1 : 1 ≤ B := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hBe
  have hL1 : 1 ≤ Real.log B := by
    have := Real.log_le_log (Real.exp_pos 1) hBe
    rwa [Real.log_exp] at this
  have hL0 : 0 ≤ Real.log B := by linarith
  -- `0 < ∑_{q∈S} 1/q`
  have hv : 0 < ∑ q ∈ bandSet B, (q : ℝ)⁻¹ := by
    have h1 : coreMass B ≤ ∑ q ∈ bandSet B, (q : ℝ)⁻¹ := by
      unfold coreMass
      calc ∑ p ∈ coreBand B, (1 : ℝ) / p = ∑ p ∈ coreBand B, (p : ℝ)⁻¹ := by
            simp only [one_div]
        _ ≤ ∑ q ∈ bandSet B, (q : ℝ)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
              fun p _ _ => by positivity
    linarith
  have hDok := labelsOK_of_admissible hD
  have hcls' := sum_class_le hB1 hM0 hv h hDok (oaiEll B) Cls K Δ tests htri Dmax hΔ hcls
  refine hcls'.trans (hnum (oaiEll B) (oaiJ C₀ B) Dmax K M ?_ ?_ ?_ hK hM0 ?_)
  · unfold oaiEll
    push_cast
    have := Nat.floor_le (show 0 ≤ B by linarith)
    linarith
  · have := oaiJ_le (by linarith : (0 : ℝ) ≤ C₀) hB1
    have h2 : C₀ * Real.log B + 1 ≤ C' * Real.log B := by
      simp only [C']; nlinarith
    linarith
  · refine hDmax.trans (Real.exp_le_exp.2 ?_)
    have : 0 ≤ B * Real.log B ^ 2 := by positivity
    have h2 : C * B * Real.log B ^ 2 ≤ C' * B * Real.log B ^ 2 := by
      have : C ≤ C' := by simp only [C']; linarith
      nlinarith
    exact h2
  · refine hM.trans ?_
    have : 0 ≤ B * Real.log B := by positivity
    have : C ≤ C' := by simp only [C']; linarith
    nlinarith

end

end GelfondSarnak.Morphic
