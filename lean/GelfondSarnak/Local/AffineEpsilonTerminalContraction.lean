import GelfondSarnak.Local.AffineEpsilonStaticPopulation
import GelfondSarnak.Local.AffineEpsilonLowerConclusion
import GelfondSarnak.Local.OriginalUpperModel
import GelfondSarnak.Local.OriginalUpperNonempty
import GelfondSarnak.Local.FiniteGoodReplacement

/-! # The complete actual affine terminal integral at the supplied epsilon

The newly fixed direction and population caps use the actual epsilon.
The original pairs, data measure, bad event and both marginal cases are
preserved. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators
namespace GelfondSarnak.Local
open Parameters Targets Probability Filter

/-- Paper: lower elimination in b:local-window.
The literal affine lower-copy terminal population has a uniform power-saving integral under its
actual original affine drawing measure. All copied inputs, affine forms, fixed signed weights,
reference defect, finite population bounds, original zero/nonzero marginals and original bad-event
mass are proved from the original hypotheses. -/
theorem exists_affine_terminal_contraction_atEpsilon {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : shape.degree = 1) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (hsmaller : epsilon ≤ localEpsilon fixed) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed epsilon N)
      (weights : LocalWeights shape), (∀ a j, weights a j 0 = 0) →
      ∀ (count : ℕ) (data : LocalData shape count), LocalHypotheses grid data →
      ∀ (hroot : ∀ i, 0 < data.mass i → LocalRootTests grid (data.datum i))
        (hQ : 4 ≤ localRadix fixed epsilon N)
        (hfallback : originalUpperFallback grid ∈ originalUpperWindows grid),
      (∫ p, affinePairTerminalAtEpsilon fixed grid weights (data.datum p.1) p.2.2 (p.2.1.val : ℤ)
        ∂affineExtendedMeasure data (affineOriginalPairKernel grid data hs hroot hQ
          (affineDirectionsAtEpsilon fixed epsilon) (originalUpperFallback grid) hfallback)) ≤
        K * (localRadix fixed epsilon N : ℝ) ^
          (-c * carryDefect (shape.base fixed.reference.2.1) (weights fixed.reference.2.1 fixed.reference.2.2)) +
            fixed.badBound / localRadix fixed epsilon N := by
  let directions := affineDirectionsAtEpsilon fixed epsilon
  let κ : Type := PUnit.{1} × Finset (Fin directions)
  let A := Fintype.card κ * localWindowCapAtEpsilon fixed epsilon
  let C₀ := 2 * originalOffsetArcConstant fixed.offsetBound fixed.massBound
  have hC₀ : 0 ≤ C₀ := by
    dsimp [C₀, originalOffsetArcConstant]
    nlinarith [fixed.offsetBound_pos, fixed.massBound_pos]
  obtain ⟨c, K, hc, hK, hcontr⟩ := exists_original_lower_contraction_atEpsilon fixed hepsilon A (A + 1)
    (by omega) C₀ fixed.badBound hC₀ fixed.badBound_pos.le
  refine ⟨c, K, hc, hK, ?_⟩
  filter_upwards [hcontr, eventually_local_height_cap_atEpsilon fixed hepsilon, eventually_ge_atTop (1 : ℝ),
    eventually_affine_cube_budget_atEpsilon fixed hs hepsilon hsmaller directions] with N hlower hheight hN hbudget
  intro grid weights hw count data hh hroot hQ hfallback
  have hZ : 0 < localOuterLength N := affinePoolLengthAtEpsilon_pos fixed epsilon hN 1
  have hb : directions * localRadix fixed epsilon N ^ 200 ≤ localOuterLength N :=
    (Nat.mul_le_mul_right _ (Nat.le_succ directions)).trans (hbudget _ le_rfl).1
  obtain ⟨slopes, hform, htests⟩ := hh.2.2.1
  obtain ⟨event, hmassEvent, hvalid⟩ := originalAffine_population_lowerData_atEpsilon grid hs data slopes hform htests hroot
  let δ : Type := Fin directions → AffineOriginalDrawSample fixed epsilon N ×
    AffineOriginalDrawSample fixed epsilon N
  let Ω : Type := AffineExtendedState N count δ
  let kernel := affineOriginalPairKernel grid data hs hroot hQ directions (originalUpperFallback grid) hfallback
  let μ := affineExtendedMeasure data kernel
  let E : Set Ω := affineExtendedGood data event
  let r := Fintype.card (OriginalRetainedPopulation κ grid)
  let a := Fintype.card (OriginalDiscardedPopulation κ grid)
  let zeroCopy : κ := affinePairZeroCopy directions
  let j₀ : Fin r := referencePopulationIndex grid zeroCopy
  let copies : κ → UpperCopy := affineStaticCopies directions
  let w := retainedPopulationWeightsAtEpsilon grid copies weights
  let weight := discardedPopulationWeightsAtEpsilon grid copies weights
  let baseIndex : Fin a → Fin shape.baseCount := fun j =>
    (discardedPopulationEnum κ grid j).2.val.1.2.1
  let bounds (p : Ω) : ∀ copy : κ, |((affinePairCopies p.2.2 copy).offset : ℝ)| ≤ localOuterLength N :=
    affinePairCopies_bound p.2.2 hb
  let f : Ω → ℝ := fun p => affinePairTerminalAtEpsilon fixed grid weights (data.datum p.1) p.2.2 (p.2.1.val : ℤ)
  have hex : ∀ p : Ω, ∃ (rg : Fin r → Polynomial ℝ) (dg : Fin a → Polynomial ℝ), p ∈ E →
      (originalAffinePopulationDatumAtEpsilon grid (data.datum p.1) p.2.1 (slopes p.1 p.2.1)
        (affinePairCopies p.2.2) (bounds p) rg dg).Valid
        (localRadix fixed epsilon N) (localInnerLength fixed epsilon N) shape.degree ∧
      f p = lowerAffineQuantity (shape.base fixed.reference.2.1) (localRadix fixed epsilon N)
        (localInnerLength fixed epsilon N) w (fun j => shape.base (baseIndex j))
        (fun j => localBaseRadix fixed epsilon N (baseIndex j)) weight
        (originalAffinePopulationDatumAtEpsilon grid (data.datum p.1) p.2.1 (slopes p.1 p.2.1)
          (affinePairCopies p.2.2) (bounds p) rg dg) := by
    intro p
    by_cases hp : p ∈ E
    · obtain ⟨rg, dg, hr, he⟩ := hvalid p.1 hp.1 p.2.1 hp.2 κ (affinePairCopies p.2.2) (bounds p)
      refine ⟨rg, dg, fun _ => ⟨hr, ?_⟩⟩
      have heq := he weights
      rw [affine_retained_weights_static_atEpsilon grid weights p.2.2,
        affine_discarded_weights_static_atEpsilon grid weights p.2.2] at heq
      exact heq
    · exact ⟨0, 0, fun he => False.elim (hp he)⟩
  choose rg dg hrg using hex
  let actual : Ω → LowerAffineDatum a r := fun p =>
    originalAffinePopulationDatumAtEpsilon grid (data.datum p.1) p.2.1 (slopes p.1 p.2.1)
      (affinePairCopies p.2.2) (bounds p) (rg p) (dg p)
  let g : Ω → ℝ := fun p => lowerAffineQuantity (shape.base fixed.reference.2.1)
    (localRadix fixed epsilon N) (localInnerLength fixed epsilon N)
    w (fun j => shape.base (baseIndex j)) (fun j => localBaseRadix fixed epsilon N (baseIndex j)) weight (actual p)
  have hμ : μ.real univ ≤ fixed.massBound := by rw [affineExtendedMeasure_mass data kernel hZ]; exact hh.1
  have hE : MeasurableSet E := (Set.toFinite E).measurableSet
  have hbad : μ.real Eᶜ ≤ fixed.badBound / localRadix fixed epsilon N := by
    rw [affineExtendedGood_complement_mass]
    exact hmassEvent
  have hcounts := original_lower_population_cards_le_atEpsilon (κ := κ) grid (fun b => (hheight grid b).1)
  have ha : a ≤ A := hcounts.2
  have hr : 0 < r := originalRetainedPopulation_card_pos grid zeroCopy
  have hrR : r ≤ A + 1 := hcounts.1.trans (Nat.le_succ A)
  have hz : ∀ p : Ω, (actual p).retainedOffsets j₀ = 0 := by
    intro p
    exact originalAffinePopulationDatumAtEpsilon_reference grid (data.datum p.1) p.2.1 (slopes p.1 p.2.1)
      (affinePairCopies p.2.2) (bounds p) (rg p) (dg p) zeroCopy
      (congrArg UpperCopy.offset (affinePairCopies_zero p.2.2))
  have hm : ∀ j, j ≠ j₀ → OriginalMarginalBound μ E
      (fun p => windowResiduesModulo (by omega : 0 < localRadix fixed epsilon N)
        (localRadix fixed epsilon N) (actual p).retainedOffsets j) C₀ := by
    intro j hj
    exact affineOriginalPopulation_marginal_atEpsilon grid data hs hroot hQ hZ hh.1 hh.2.2.2 directions
      (originalUpperFallback grid) hfallback E (fun p => (actual p).retainedOffsets)
      (fun p j => originalAffinePopulationDatumAtEpsilon_offset grid data p (slopes p.1 p.2.1)
        (bounds p) (rg p) (dg p) j) j hj
  have hlow := hlower a r ha hr hrR Ω μ hμ E hE w
    (retainedPopulationWeightsAtEpsilon_zero grid copies weights hw) j₀ baseIndex weight actual
    (fun p hp => (hrg p hp).1) hz hbad hm
  have hdefect : carryDefect (shape.base fixed.reference.2.1) (w j₀) =
      carryDefect (shape.base fixed.reference.2.1) (weights fixed.reference.2.1 fixed.reference.2.2) :=
    retainedPopulationWeightsAtEpsilon_reference_defect grid copies weights zeroCopy
  rw [hdefect] at hlow
  have hf : ∀ p : Ω, 0 ≤ f p ∧ f p ≤ 1 := fun p =>
    affinePairTerminalAtEpsilon_bounds fixed grid weights (data.datum p.1) p.2.2 (p.2.1.val : ℤ)
  have hg : ∀ p : Ω, 0 ≤ g p ∧ g p ≤ 1 := fun _ => ⟨lowerAffineQuantity_nonneg .., lowerAffineQuantity_le_one ..⟩
  exact (integral_unit_replace_on_good μ f g hf hg E (fun p hp => (hrg p hp).2)).trans (add_le_add hlow hbad)

end GelfondSarnak.Local
