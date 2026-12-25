module

public import GelfondSarnak.Local.LowerPadding

@[expose] public section

/-! # The complete bounded lower conclusion includes empty discarded families -/

set_option autoImplicit false
noncomputable section
open Classical MeasureTheory Set

namespace GelfondSarnak.Local

/-- The lower estimate with room for one neutral padding coordinate.
The discarded family may now be empty. -/
def CompleteLowerContractionBound (a r d q : ℕ) (C M C₀ B c K : ℝ) (hq : 2 ≤ q) : Prop :=
    ∀ (Ω : Type) [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
      (μ : Measure Ω) [IsFiniteMeasure μ], μ.real univ ≤ M →
    ∀ (E : Set Ω), MeasurableSet E →
    ∀ (Q W L k : ℕ), 4 ≤ Q → q ^ k = Q →
      (Q : ℝ) ^ (100 : ℝ) ≤ (W : ℝ) → Q ^ 6 * W ≤ L → (a + 2) * W ≤ L →
    ∀ (w : Fin r → ℕ → ℝ), (∀ j, w j 0 = 0) →
    ∀ (j₀ : Fin r) (base grid : Fin a → ℕ),
      (∀ j, 4 ≤ grid j ∧ grid j ≤ Q) → (∀ j, (Q : ℝ) ≤ C * grid j) →
    ∀ (weight : Fin a → ℕ → ℝ) (data : Ω → LowerAffineDatum a r),
      (∀ x ∈ E, (data x).Valid Q L d) →
      (∀ x, (data x).retainedOffsets j₀ = 0) →
      μ.real Eᶜ ≤ B / Q →
      (∀ j, j ≠ j₀ → OriginalMarginalBound μ E
        (fun x => windowResiduesModulo (pow_pos (by omega : 0 < q) k) Q
          (data x).retainedOffsets j) C₀) →
      (∫ x, lowerAffineQuantity q Q L w base grid weight (data x) ∂μ) ≤
        K * (Q : ℝ) ^ (-c * carryDefect q (w j₀))

/-- Paper: lower elimination in b:local-window.
The original quantity with any number of discarded factors, including
zero, inherits the proved positive-count estimate by neutral padding. -/
theorem completeLowerContractionBound_of_padded {a r d q : ℕ} {C M C₀ B c K : ℝ}
    {hq : 2 ≤ q} (hC : 1 ≤ C)
    (h : LowerContractionBound (a + 1) r d q C M C₀ B c K hq) :
    CompleteLowerContractionBound a r d q C M C₀ B c K hq := by
  intro Ω _ _ _ μ _ hmass E hE Q W L k hQ hQeq hW hL hsize w hw j₀ base grid hgrid hcompare weight data hdata hzero hbad hmargin
  have hgrid' (j : Fin (a + 1)) : 4 ≤ (Fin.cons Q grid : Fin (a + 1) → ℕ) j ∧ (Fin.cons Q grid : Fin (a + 1) → ℕ) j ≤ Q := by
    refine Fin.cases ?_ (fun i => ?_) j
    · exact ⟨hQ, le_rfl⟩
    · exact hgrid i
  have hcompare' (j : Fin (a + 1)) : (Q : ℝ) ≤ C * ((Fin.cons Q grid : Fin (a + 1) → ℕ) j : ℝ) := by
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa only [Fin.cons_zero, one_mul] using mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg Q)
    · exact hcompare i
  have hh := h Ω μ hmass E hE Q W L k hQ hQeq hW hL (by simpa only [Nat.add_assoc] using hsize)
    w hw j₀ (Fin.cons q base) (Fin.cons Q grid) hgrid' hcompare'
    (Fin.cons (fun _ => 0) weight) (fun x => (data x).pad)
    (fun x hx => (data x).pad_valid (by omega) (hdata x hx)) hzero hbad hmargin
  simpa only [lowerAffineQuantity_pad] using hh

/-- Paper: b:local-window, final uniformity paragraph.
One positive gain works for every structurally bounded original family,
including the empty discarded family, before all digit weights and data. -/
theorem exists_uniform_complete_lower_contraction (A R d q : ℕ)
    (hR : 0 < R) (hd : 1 ≤ d) (hq : 2 ≤ q)
    (C M C₀ B : ℝ) (hC : 1 ≤ C) (hM : 0 ≤ M) (hC₀ : 0 ≤ C₀) (hB : 0 ≤ B) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ a r : ℕ,
      a ≤ A → 0 < r → r ≤ R → CompleteLowerContractionBound a r d q C M C₀ B c K hq := by
  obtain ⟨c, K, hc, hK, hb⟩ := exists_uniform_bounded_lower_contraction (A + 1) R d q
    (by omega) hR hd hq C M C₀ B hC hM hC₀ hB
  exact ⟨c, K, hc, hK, fun a r ha hr hrR => completeLowerContractionBound_of_padded hC
    (hb (a + 1) r (by omega) (by omega) hr hrR)⟩

end GelfondSarnak.Local
