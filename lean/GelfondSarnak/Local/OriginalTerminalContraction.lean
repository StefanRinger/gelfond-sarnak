module

public import GelfondSarnak.Local.OriginalTerminalMarginals
public import GelfondSarnak.Local.OriginalGoodEvent

@[expose] public section

/-! # The complete original nonlinear terminal lower integral -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GelfondSarnak.Local
open Classical Parameters Targets Drawing Probability Filter MeasureTheory Set
open scoped BigOperators

/-- Paper: lower elimination in b:local-window. The actual terminal original nonlinear population
has a power-saving integral under its full unchanged original measure. The fixed constants precede
the scale, original data and digit weights. All affine forms, copied inputs, finite populations,
reference defect, bad mass and original zero/nonzero offset marginals are discharged from the
original hypotheses; the sole displayed additive cost is the original bad-event mass. -/
theorem exists_original_terminal_contraction {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (weights : LocalWeights shape), (∀ a j, weights a j 0 = 0) →
      ∀ (count : ℕ) (data : LocalData shape count), LocalHypotheses grid data →
      ∀ (hpos : ∀ k, 0 < originalInputLength fixed N k)
        (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
        (_ : MeasurableSpace (OriginalUpperHistory fixed N))
        (_ : MeasurableSingletonClass (OriginalUpperHistory fixed N)),
      (∫ p, originalUpperTerminalValue fixed hs grid weights data hQ p.1 p.2.1 p.2.2
        ∂originalExtendedMeasure data hpos (originalUpperJointKernel fixed hs grid weights data hQ)) ≤
        K * (localRadix fixed (localEpsilon fixed) N : ℝ) ^
          (-c * carryDefect (shape.base fixed.reference.2.1) (weights fixed.reference.2.1 fixed.reference.2.2)) +
            fixed.badBound / localRadix fixed (localEpsilon fixed) N := by
  let A := Fintype.card (OriginalTerminalCopy fixed) * localWindowCap fixed
  let C₀ := 2 * originalOffsetArcConstant fixed.offsetBound fixed.massBound
  have hC₀ : 0 ≤ C₀ := by
    dsimp [C₀, originalOffsetArcConstant]
    nlinarith [fixed.offsetBound_pos, fixed.massBound_pos]
  obtain ⟨c, K, hc, hK, hcontr⟩ := exists_original_lower_contraction fixed A (A + 1)
    (by omega) C₀ fixed.badBound hC₀ fixed.badBound_pos.le
  refine ⟨c, K, hc, hK, ?_⟩
  filter_upwards [hcontr, eventually_originalTerminal_lowerData fixed hs,
    eventually_originalTerminal_marginals fixed hs, eventually_local_height_cap fixed]
    with N hlower hdata hmarg hheight
  intro grid weights hw count data hh hpos hQ _ _
  obtain ⟨slopes, hform, htests⟩ := hh.2.2.1
  obtain ⟨event, hadmissible, hmassEvent, hvalid⟩ :=
    hdata grid weights count data slopes hform htests hh.2.1 hQ
  let Ω := OriginalExtendedState fixed N count (OriginalUpperHistory fixed N)
  let μ := originalExtendedMeasure data hpos (originalUpperJointKernel fixed hs grid weights data hQ)
  let E : Set Ω := originalExtendedGood data event
  let r := Fintype.card (OriginalRetainedPopulation (OriginalTerminalCopy fixed) grid)
  let a := Fintype.card (OriginalDiscardedPopulation (OriginalTerminalCopy fixed) grid)
  let zeroCopy := zeroUpperCopyIndex (originalUpperDirections fixed) (leafCount fixed)
  let j₀ : Fin r := referencePopulationIndex grid zeroCopy
  let copies := upperPatternCopies (originalUpperDirections fixed) (leafCount fixed)
  let w := retainedPopulationWeights grid copies weights
  let weight := discardedPopulationWeights grid copies weights
  let baseIndex : Fin a → Fin shape.baseCount := fun j =>
    (discardedPopulationEnum (OriginalTerminalCopy fixed) grid j).2.val.1.2.1
  let f : Ω → ℝ := fun p => originalUpperTerminalValue fixed hs grid weights data hQ p.1 p.2.1 p.2.2
  have hex : ∀ p : Ω, ∃ (rg : Fin r → Polynomial ℝ) (dg : Fin a → Polynomial ℝ), p ∈ E →
      (originalTerminalLowerDatum hs grid data slopes hadmissible p rg dg).Valid
        (localRadix fixed (localEpsilon fixed) N) (localInnerLength fixed (localEpsilon fixed) N) shape.degree ∧
      f p = lowerAffineQuantity (shape.base fixed.reference.2.1) (localRadix fixed (localEpsilon fixed) N)
        (localInnerLength fixed (localEpsilon fixed) N) w (fun j => shape.base (baseIndex j))
        (fun j => localBaseRadix fixed (localEpsilon fixed) N (baseIndex j)) weight
        (originalTerminalLowerDatum hs grid data slopes hadmissible p rg dg) := by
    intro p
    by_cases hp : p ∈ E
    · obtain ⟨rg, dg, hr, he⟩ := hvalid p hp.1 hp.2
      exact ⟨rg, dg, fun _ => ⟨hr, he⟩⟩
    · exact ⟨0, 0, fun he => False.elim (hp he)⟩
  choose rg dg hrg using hex
  let actual : Ω → LowerAffineDatum a r := fun p =>
    originalTerminalLowerDatum hs grid data slopes hadmissible p (rg p) (dg p)
  let g : Ω → ℝ := fun p => lowerAffineQuantity (shape.base fixed.reference.2.1)
    (localRadix fixed (localEpsilon fixed) N) (localInnerLength fixed (localEpsilon fixed) N)
    w (fun j => shape.base (baseIndex j)) (fun j => localBaseRadix fixed (localEpsilon fixed) N (baseIndex j)) weight (actual p)
  have hμ : μ.real univ ≤ fixed.massBound := by rw [originalExtendedMeasure_mass]; exact hh.1
  have hE : MeasurableSet E := (Set.toFinite E).measurableSet
  have hbad : μ.real Eᶜ ≤ fixed.badBound / localRadix fixed (localEpsilon fixed) N := by
    rw [originalExtendedGood_complement_mass]
    exact hmassEvent
  have hcounts := original_lower_population_cards_le (κ := OriginalTerminalCopy fixed) grid (fun b => (hheight grid b).1)
  have ha : a ≤ A := hcounts.2
  have hr : 0 < r := originalRetainedPopulation_card_pos grid zeroCopy
  have hrR : r ≤ A + 1 := hcounts.1.trans (Nat.le_succ A)
  have hz : ∀ p : Ω, (actual p).retainedOffsets j₀ = 0 := fun p =>
    originalTerminalLowerDatum_reference hs grid data slopes hadmissible p (rg p) (dg p)
  have hm := hmarg grid weights count data hh slopes hQ hpos inferInstance inferInstance E hadmissible rg dg
  have hb := hlower a r ha hr hrR Ω μ hμ E hE w
    (retainedPopulationWeights_zero grid copies weights hw) j₀ baseIndex weight actual
    (fun p hp => (hrg p hp).1) hz hbad hm
  have hdefect : carryDefect (shape.base fixed.reference.2.1) (w j₀) =
      carryDefect (shape.base fixed.reference.2.1) (weights fixed.reference.2.1 fixed.reference.2.2) :=
    retainedPopulationWeights_reference_defect grid copies weights zeroCopy
  rw [hdefect] at hb
  have hf : ∀ p : Ω, 0 ≤ f p ∧ f p ≤ 1 := fun p => originalUpperTerminalValue_bounds fixed hs grid weights data hQ p.1 p.2.1 p.2.2
  have hg : ∀ p : Ω, 0 ≤ g p ∧ g p ≤ 1 := fun _ => ⟨lowerAffineQuantity_nonneg .., lowerAffineQuantity_le_one ..⟩
  have heq : ∀ p ∈ E, f p = g p := fun p hp => (hrg p hp).2
  exact (integral_le_of_good_representation μ f g hf hg E heq).trans (add_le_add hb hbad)

end GelfondSarnak.Local
