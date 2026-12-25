module

public import GelfondSarnak.Local.LowerConclusion

@[expose] public section

/-! # One lower contraction for every structurally bounded copy count -/

set_option autoImplicit false
noncomputable section
open Classical MeasureTheory Set

namespace GelfondSarnak.Local

/-- The proved lower-contraction conclusion, with its exact original
finite-measure, marginal and affine-data inputs exposed. -/
def LowerContractionBound (a r d q : ℕ) (C M C₀ B c K : ℝ) (hq : 2 ≤ q) : Prop :=
    ∀ (Ω : Type) [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
      (μ : Measure Ω) [IsFiniteMeasure μ], μ.real univ ≤ M →
    ∀ (E : Set Ω), MeasurableSet E →
    ∀ (Q W L k : ℕ), 4 ≤ Q → q ^ k = Q →
      (Q : ℝ) ^ (100 : ℝ) ≤ (W : ℝ) → Q ^ 6 * W ≤ L → (a + 1) * W ≤ L →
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

/-- Paper: b:local-window. Decreasing the positive saving and enlarging
the fixed constant preserve the original lower estimate uniformly in the weights. -/
theorem LowerContractionBound.mono {a r d q : ℕ} {C M C₀ B c K c' K' : ℝ} {hq : 2 ≤ q}
    (h : LowerContractionBound a r d q C M C₀ B c K hq)
    (hc : c' ≤ c) (hK : K ≤ K') (hK' : 0 ≤ K') :
    LowerContractionBound a r d q C M C₀ B c' K' hq := by
  intro Ω _ _ _ μ _ hmass E hE Q W L k hQ hQeq hW hL hsize w hw j₀ base grid hgrid hcompare weight data hdata hzero hbad hmargin
  have hh := h Ω μ hmass E hE Q W L k hQ hQeq hW hL hsize w hw j₀ base grid hgrid hcompare weight data hdata hzero hbad hmargin
  apply hh.trans
  apply mul_le_mul hK _ (Real.rpow_nonneg (Nat.cast_nonneg Q) _) hK'
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ Q by omega))
  have hD := carryDefect_nonneg q (w j₀)
  nlinarith

/-- Paper: b:local-window. Every fixed positive copy count has the
actual lower estimate proved by the carry and elimination chain. -/
theorem exists_lowerContractionBound (a r d q : ℕ)
    (ha : 0 < a) (hr : 0 < r) (hd : 1 ≤ d) (hq : 2 ≤ q)
    (C M C₀ B : ℝ) (hC : 1 ≤ C) (hM : 0 ≤ M) (hC₀ : 0 ≤ C₀) (hB : 0 ≤ B) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ LowerContractionBound a r d q C M C₀ B c K hq :=
  exists_uniform_lower_contraction a r d q ha hr hd hq C M C₀ B hC hM hC₀ hB

/-- Paper: b:local-window, final uniformity paragraph.
A single positive saving and constant work for all original lower data
with structurally bounded retained and discarded copy counts. They are
chosen before the digit weights, growing scale and polynomial data. -/
theorem exists_uniform_bounded_lower_contraction (A R d q : ℕ)
    (hA : 0 < A) (hR : 0 < R) (hd : 1 ≤ d) (hq : 2 ≤ q)
    (C M C₀ B : ℝ) (hC : 1 ≤ C) (hM : 0 ≤ M) (hC₀ : 0 ≤ C₀) (hB : 0 ≤ B) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ a r : ℕ,
      0 < a → a ≤ A → 0 < r → r ≤ R → LowerContractionBound a r d q C M C₀ B c K hq := by
  letI : Nonempty (Fin A) := ⟨⟨0, hA⟩⟩
  letI : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  have hex (j : Fin A × Fin R) := exists_lowerContractionBound
    (j.1.val + 1) (j.2.val + 1) d q (by omega) (by omega) hd hq C M C₀ B hC hM hC₀ hB
  choose c K hc hK hb using hex
  let c₀ := Finset.univ.inf' Finset.univ_nonempty c
  let K₀ := Finset.univ.sup' Finset.univ_nonempty K
  have hc₀ : 0 < c₀ := (Finset.lt_inf'_iff _).mpr (by simpa using hc)
  have hK₀ : 0 < K₀ := (hK (Classical.arbitrary (Fin A × Fin R))).trans_le
    (Finset.le_sup' K (Finset.mem_univ _))
  refine ⟨c₀, K₀, hc₀, hK₀, ?_⟩
  intro a r ha haA hr hrR
  let j : Fin A × Fin R := (⟨a - 1, by omega⟩, ⟨r - 1, by omega⟩)
  have hh := (hb j).mono (Finset.inf'_le c (Finset.mem_univ j))
    (Finset.le_sup' K (Finset.mem_univ j)) hK₀.le
  have hja : j.1.val + 1 = a := by dsimp [j]; omega
  have hjr : j.2.val + 1 = r := by dsimp [j]; omega
  simpa only [hja, hjr] using hh

end GelfondSarnak.Local
