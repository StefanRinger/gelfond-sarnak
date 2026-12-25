import GelfondSarnak.AutomaticOrbits.TwoReadoutAffineTerminal
import GelfondSarnak.AutomaticOrbits.TwoReadoutMixture
import GelfondSarnak.AutomaticOrbits.TwoReadoutStatements
import GelfondSarnak.Local.AffineSmallerEpsilon

/-!
# The affine branch of the two-readout local theorem

Paper, `integer-fixed.tex` for `s = 1` ("take exactly the affine Type I grid … and
`0 < ε_0 ≤ 10^{-6}Λ_0`") at every fixed `0 < ε ≤ localEpsilon fixed`:

* `exists_affine_terminal_two_contraction_atEpsilon`: the terminal moment gives a fixed power
  saving (`Local.exists_uniform_cell_moment_contraction` with the two-readout constants);
* `exists_affine_two_contraction_unit_atEpsilon`: with the single affine stage and the final root
  (`Local.final_original_moment_contraction`) the quantity has a power saving for unit
  upper and discarded tables;
* `twoReadoutAffine_holds : TwoReadoutAffineStatement`, through the unit mixture
  (`dilTwoContractionQuantity_le_of_unit`).

Adapted copies of `Local.exists_affine_terminal_contraction_atEpsilon`,
`Local.eventually_affine_local_from_terminal_atEpsilon` and `Local.affine_local_at_smaller_epsilon`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Classical MeasureTheory
open scoped BigOperators

namespace GelfondSarnak.AutomaticOrbits
open Parameters Targets Probability Filter Local Drawing

/-- Paper, `integer-fixed.tex`: a fixed positive retained exponent gives a fixed
positive terminal saving for two readouts in the affine branch. -/
theorem exists_affine_terminal_two_contraction_atEpsilon {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : shape.degree = 1)
    (hretained : fixed.retained = {fixed.reference}) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hsmaller : epsilon ≤ localEpsilon fixed) (c d : ℕ) (hd : 1 ≤ d) (hdc : d ≤ c)
    (zeta retainedConstant : ℝ) (hzeta : 0 < zeta) (hK : 0 ≤ retainedConstant) :
    ∃ gain constant : ℝ, 0 < gain ∧ 0 < constant ∧
      ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed epsilon N)
        (tableC tableD : OriginalWindowIndex shape → ℕ → ℂ),
        (∀ j ∈ originalFullWindows fixed epsilon N, ∀ v,
          v < localBaseRadix fixed epsilon N j.1.2.1 → ‖tableC j v‖ ≤ 1 ∧ ‖tableD j v‖ ≤ 1) →
        (∀ j ∈ originalDiscardedWindows grid, ∀ v,
          v < localBaseRadix fixed epsilon N j.1.2.1 → ‖tableC j v‖ = 1 ∧ ‖tableD j v‖ = 1) →
        DilTwoRetainedTest (shape.base fixed.reference.2.1) (dilTwoRadixExponent fixed epsilon N)
          c d (shape.base_ge_two fixed.reference.2.1)
          (tableC ⟨fixed.reference, grid.retainedHeight⟩)
          (tableD ⟨fixed.reference, grid.retainedHeight⟩) (affineTwoCubeCap fixed epsilon)
          (affineTwoCopyCap fixed epsilon) zeta retainedConstant →
        ∀ (count : ℕ) (data : LocalData shape count), DilTwoHypotheses grid data →
        ∀ (shiftC shiftD : Fin count → LocalLabel shape → ℝ)
          (hroot : ∀ i, 0 < data.mass i → LocalRootTests grid (data.datum i))
          (hQ : 4 ≤ localRadix fixed epsilon N)
          (hfallback : originalUpperFallback grid ∈ originalUpperWindows grid),
          (∫ point, affineTwoPairTerminal fixed grid c d tableC tableD (data.datum point.1)
              (shiftC point.1) (shiftD point.1) point.2.2 (point.2.1.val : ℤ)
            ∂affineExtendedMeasure data (affineOriginalPairKernel grid data hs hroot hQ
              (affineDirectionsAtEpsilon fixed epsilon) (originalUpperFallback grid)
              hfallback)) ≤
            constant * (localRadix fixed epsilon N : ℝ) ^ (-gain) := by
  have hC : (0 : ℝ) ≤ 2 * c * localBaseCap shape := by positivity
  obtain ⟨gain, constant, hgain, hconstant, hbudget⟩ :=
    exists_uniform_cell_moment_contraction (affineTwoCubeCap fixed epsilon)
      (2 * c * d * affineTwoCopyCap fixed epsilon) 1
      (2 * c * localBaseCap shape) fixed.massBound fixed.badBound zeta
      (twoRetainedConstant fixed c retainedConstant)
      hC fixed.massBound_pos.le fixed.badBound_pos.le hzeta
      (twoRetainedConstant_nonneg fixed c hK)
  refine ⟨gain, constant, hgain, hconstant, ?_⟩
  filter_upwards [eventually_affine_terminal_two_moment_atEpsilon fixed hs hretained hepsilon
      hsmaller c d hd hdc,
    eventually_local_height_cap_atEpsilon fixed hepsilon,
    eventually_original_lower_lt_upper_atEpsilon fixed hepsilon hsmaller,
    eventually_ge_atTop (1 : ℝ)] with N hmoment hheight hstrict hN
  intro grid tableC tableD hbound hunit hretTest count data hh shiftC shiftD hroot hQ hfallback
  obtain ⟨event, hmassEvent, hmomentEvent⟩ :=
    hmoment grid tableC tableD hbound hunit zeta retainedConstant hK hretTest count data hh
      shiftC shiftD hroot hQ hfallback
  let directions := affineDirectionsAtEpsilon fixed epsilon
  let κ : Type := AffinePairCopy directions
  let Omega := AffineExtendedState N count
    (Fin directions → AffineOriginalDrawSample fixed epsilon N ×
      AffineOriginalDrawSample fixed epsilon N)
  let kernel := affineOriginalPairKernel grid data hs hroot hQ directions
    (originalUpperFallback grid) hfallback
  let measure := affineExtendedMeasure data kernel
  let good : Set Omega := affineExtendedGood data event
  let f : Omega → ℝ := fun point => affineTwoPairTerminal fixed grid c d tableC tableD
    (data.datum point.1) (shiftC point.1) (shiftD point.1) point.2.2 (point.2.1.val : ℤ)
  have hboundLower : ∀ j ∈ originalLowerWindows grid, ∀ v,
      v < localBaseRadix fixed epsilon N j.1.2.1 → ‖tableC j v‖ ≤ 1 ∧ ‖tableD j v‖ ≤ 1 := by
    intro j hj v hv
    apply hbound j _ v hv
    rw [original_windows_partition grid (fun b => (hstrict grid b).le)]
    exact Finset.mem_union_left _ hj
  have hf (point : Omega) : 0 ≤ f point ∧ f point ≤ 1 :=
    affineTwoPairTerminal_bounds fixed grid c d tableC tableD hboundLower (data.datum point.1)
      (shiftC point.1) (shiftD point.1) point.2.2 (point.2.1.val : ℤ)
  have hZ : 0 < localOuterLength N := affinePoolLengthAtEpsilon_pos fixed epsilon hN 1
  have hmass : measure.real Set.univ ≤ fixed.massBound := by
    rw [affineExtendedMeasure_mass data kernel hZ]
    exact hh.2.1
  have hgood : MeasurableSet good := (Set.toFinite good).measurableSet
  have hbad : measure.real goodᶜ ≤ fixed.badBound / localRadix fixed epsilon N := by
    rw [affineExtendedGood_complement_mass]
    exact hmassEvent
  have hcounts := original_lower_population_cards_le_atEpsilon (κ := κ) grid
    (fun b => (hheight grid b).1)
  have ha : Fintype.card (OriginalDiscardedPopulation κ grid) + 1 ≤
      affineTwoCubeCap fixed epsilon := Nat.add_le_add_right hcounts.2 1
  have hr : 2 * c * d * Fintype.card (OriginalRetainedPopulation κ grid) ≤
      2 * c * d * affineTwoCopyCap fixed epsilon := Nat.mul_le_mul_left _ hcounts.1
  exact hbudget Omega measure hmass f (measurable_of_countable f)
    (fun point => (hf point).1) (fun point => (hf point).2) good hgood
    (localRadix fixed epsilon N : ℝ)
    (by exact_mod_cast (show 1 ≤ localRadix fixed epsilon N by omega))
    _ _ ha hr hbad hmomentEvent

/-- The two-readout inner mean has modulus at most one for bounded tables. -/
theorem norm_dilTwoInnerMean_le_one {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N : ℝ) (c d : ℕ) (tableC tableD : OriginalWindowIndex shape → ℕ → ℂ)
    (hbound : ∀ j ∈ originalFullWindows fixed epsilon N, ∀ v,
      v < localBaseRadix fixed epsilon N j.1.2.1 → ‖tableC j v‖ ≤ 1 ∧ ‖tableD j v‖ ≤ 1)
    (datum : LocalDatum shape) (shiftC shiftD : LocalLabel shape → ℝ) :
    ‖dilTwoInnerMean fixed epsilon N c d tableC tableD datum shiftC shiftD‖ ≤ 1 := by
  rw [dilTwoInnerMean_eq_original]
  exact norm_intervalMean_le _ _ _ (fun _ => norm_originalTwoInnerAt_le_one fixed epsilon N c d
    tableC tableD hbound datum shiftC shiftD _)

/-- The closing constant of the affine two-readout local theorem. -/
def affineTwoClosingConstant {shape : LocalShape} (fixed : LocalFixed shape) (epsilon : ℝ)
    (c : ℕ) (K : ℝ) : ℝ :=
  max fixed.massBound (K + fixed.massBound *
    affineTwoUpperError fixed epsilon c (affineDirectionsAtEpsilon fixed epsilon))

theorem affineTwoClosingConstant_pos {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon : ℝ) (c : ℕ) (K : ℝ) : 0 < affineTwoClosingConstant fixed epsilon c K :=
  fixed.massBound_pos.trans_le (le_max_left _ _)

/-- Paper, `integer-fixed.tex` for `s = 1`: the two-readout quantity has a fixed
power saving when the upper and discarded tables are unit (adapted copy of
`Local.eventually_affine_local_from_terminal_atEpsilon` and
`Local.affine_local_at_smaller_epsilon`). -/
theorem exists_affine_two_contraction_unit_atEpsilon {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : shape.degree = 1)
    (hretained : fixed.retained = {fixed.reference}) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hsmaller : epsilon ≤ localEpsilon fixed) (c d : ℕ) (hd : 1 ≤ d) (hdc : d ≤ c)
    (zeta retainedConstant : ℝ) (hzeta : 0 < zeta) (hK : 0 ≤ retainedConstant) :
    ∃ gain constant : ℝ, 0 < gain ∧ 0 < constant ∧
      ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed epsilon N)
        (tableC tableD : OriginalWindowIndex shape → ℕ → ℂ),
        (∀ j ∈ originalFullWindows fixed epsilon N, ∀ v,
          v < localBaseRadix fixed epsilon N j.1.2.1 → ‖tableC j v‖ ≤ 1 ∧ ‖tableD j v‖ ≤ 1) →
        (∀ j ∈ originalUpperWindows grid, ∀ v,
          v < localBaseRadix fixed epsilon N j.1.2.1 → ‖tableC j v‖ = 1 ∧ ‖tableD j v‖ = 1) →
        (∀ j ∈ originalDiscardedWindows grid, ∀ v,
          v < localBaseRadix fixed epsilon N j.1.2.1 → ‖tableC j v‖ = 1 ∧ ‖tableD j v‖ = 1) →
        DilTwoRetainedTest (shape.base fixed.reference.2.1) (dilTwoRadixExponent fixed epsilon N)
          c d (shape.base_ge_two fixed.reference.2.1)
          (tableC ⟨fixed.reference, grid.retainedHeight⟩)
          (tableD ⟨fixed.reference, grid.retainedHeight⟩) (affineTwoCubeCap fixed epsilon)
          (affineTwoCopyCap fixed epsilon) zeta retainedConstant →
        ∀ (count : ℕ) (data : LocalData shape count), DilTwoHypotheses grid data →
        ∀ (shiftC shiftD : Fin count → LocalLabel shape → ℝ) (amplitude : Fin count → ℂ),
          (∀ i, ‖amplitude i‖ ≤ 1) →
          dilTwoContractionQuantity fixed epsilon N c d tableC tableD data shiftC shiftD
              amplitude ≤
            constant * (localRadix fixed epsilon N : ℝ) ^ (-gain) := by
  obtain ⟨g, K, hg, hK', hterminal⟩ :=
    exists_affine_terminal_two_contraction_atEpsilon fixed hs hretained hepsilon hsmaller c d hd
      hdc zeta retainedConstant hzeta hK
  let directions := affineDirectionsAtEpsilon fixed epsilon
  refine ⟨finalMomentGain g (2 ^ directions), affineTwoClosingConstant fixed epsilon c K,
    finalMomentGain_pos hg (pow_pos (by decide : 0 < 2) directions),
    affineTwoClosingConstant_pos fixed epsilon c K, ?_⟩
  filter_upwards [hterminal,
    eventually_affine_two_moment_atEpsilon fixed hs hepsilon hsmaller c d hd hdc,
    eventually_localRadix_ge_atEpsilon fixed hepsilon 4,
    eventually_original_lower_lt_upper_atEpsilon fixed hepsilon hsmaller,
    eventually_ge_atTop (1 : ℝ)] with N hterm hmoment hQ hheight hN
  intro grid tableC tableD hbound hupper hdiscarded hretTest count data hh shiftC shiftD
    amplitude hamp
  have hfallback := originalUpperFallback_mem grid (hheight grid fixed.reference.2.1)
  let hroot : ∀ i, 0 < data.mass i → LocalRootTests grid (data.datum i) :=
    fun i hi => (hh.2.2.1 i hi).2
  let kernel := affineOriginalPairKernel grid data hs hroot hQ directions
    (originalUpperFallback grid) hfallback
  let μ := affineExtendedMeasure data kernel
  let f (p : AffineExtendedState N count (Fin directions → AffineOriginalDrawSample fixed epsilon N ×
      AffineOriginalDrawSample fixed epsilon N)) :=
    ‖dilTwoInnerMean fixed epsilon N c d tableC tableD (data.datum p.1) (shiftC p.1)
      (shiftD p.1)‖
  have hZ : 0 < localOuterLength N := affinePoolLengthAtEpsilon_pos fixed epsilon hN 1
  have hm := hmoment hN grid tableC tableD hbound hupper count data shiftC shiftD hroot hh.2.1 hQ
    hfallback
  have ht := hterm grid tableC tableD hbound hdiscarded hretTest count data hh shiftC shiftD
    hroot hQ hfallback
  have hm' : (∫ p, f p ^ (2 ^ directions) ∂μ) ≤
      K * (localRadix fixed epsilon N : ℝ) ^ (-g * (1 : ℝ)) +
        fixed.massBound * affineTwoUpperError fixed epsilon c directions /
          localRadix fixed epsilon N := by
    rw [mul_one]
    exact hm.trans (add_le_add ht le_rfl)
  have hmass : μ.real Set.univ ≤ fixed.massBound := by
    rw [affineExtendedMeasure_mass data kernel hZ]
    exact hh.2.1
  have hv := affine_two_target_initial_integral fixed epsilon c d tableC tableD data shiftC shiftD
    kernel hZ amplitude hamp
  have hfin := final_original_moment_contraction μ f (measurable_of_countable f)
    (fun _ => norm_nonneg _)
    (fun p => norm_dilTwoInnerMean_le_one fixed epsilon N c d tableC tableD hbound
      (data.datum p.1) (shiftC p.1) (shiftD p.1))
    (by exact_mod_cast (show 1 ≤ localRadix fixed epsilon N by omega))
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 2) hK'.le
    (mul_nonneg fixed.massBound_pos.le (affineTwoUpperError_nonneg fixed epsilon c directions))
    hmass (pow_pos (by decide : 0 < 2) directions) hm'
  refine hv.trans (hfin.trans_eq ?_)
  simp only [mul_one, affineTwoClosingConstant]
  rfl

/-- Paper, `integer-fixed.tex` for `s = 1`: the two-readout local theorem at every
fixed `0 < ε ≤ localEpsilon fixed`, with the caps fixed by the model and `ε`. -/
theorem twoReadoutAffine_holds : TwoReadoutAffineStatement := by
  intro shape fixed hs _ _ hretained epsilon hepsilon hsmaller
  refine ⟨affineTwoCubeCap fixed epsilon, affineTwoCopyCap fixed epsilon, ?_⟩
  intro c d hd hdc _ _ zeta retainedConstant hzeta hK
  obtain ⟨gain, constant, hgain, hconstant, hlocal⟩ :=
    exists_affine_two_contraction_unit_atEpsilon fixed hs hretained hepsilon hsmaller c d hd
      hdc.le zeta retainedConstant hzeta hK
  refine ⟨gain, constant, hgain, hconstant, ?_⟩
  filter_upwards [hlocal, eventually_original_lower_lt_upper_atEpsilon fixed hepsilon hsmaller]
    with N hlocal hheight
  intro grid tableC tableD hbound htest count data hh shiftC shiftD amplitude hamp
  apply dilTwoContractionQuantity_le_of_unit grid (fun b => (hheight grid b).le) c d tableC
    tableD hbound data shiftC shiftD amplitude
  intro TC TD hTbound hupper hdiscarded hrefC hrefD
  apply hlocal grid TC TD hTbound hupper hdiscarded _ count data hh shiftC shiftD amplitude hamp
  rw [hrefC, hrefD]
  exact htest

end GelfondSarnak.AutomaticOrbits
