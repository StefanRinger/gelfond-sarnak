import GelfondSarnak.AutomaticOrbits.TwoReadoutTerminal
import GelfondSarnak.AutomaticOrbits.TwoReadoutStatements
import GelfondSarnak.AutomaticOrbits.TwoReadoutMixture

/-!
# The nonlinear branch of the two-readout local theorem

Paper, `integer-fixed.tex`, for `s ≥ 2` at `ε = localEpsilon fixed`:

* `exists_original_terminal_two_contraction`: the terminal two-readout moment gives a fixed power
  saving (`Local.exists_uniform_cell_moment_contraction` with the two-readout constants);
* `exists_original_two_contraction_unit_ordinary`: with the upper iteration, the tree
  substitution and the final roots (`Local.final_original_contraction`), the two-readout
  quantity has a power saving when the upper and discarded tables are unit;
* the unit mixture of `TwoReadoutMixture.lean` (`dilTwoContractionQuantity_le_of_unit`) removes the
  unit assumption on the ordinary tables; the retained tables are unchanged;
* `twoReadoutNonlinear_holds : TwoReadoutNonlinearStatement`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Classical MeasureTheory
open scoped BigOperators

namespace GelfondSarnak.AutomaticOrbits
open Parameters Targets Probability Filter Local Drawing

/-! ## The terminal contraction -/

/-- Paper, `integer-fixed.tex`: a fixed positive retained exponent gives a fixed
positive terminal saving for two readouts (adapted copy of
`Local.exists_original_terminal_cell_contraction`). -/
theorem exists_original_terminal_two_contraction {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree)
    (hretained : fixed.retained = {fixed.reference}) (c d : ℕ) (hd : 1 ≤ d) (hdc : d ≤ c)
    (zeta retainedConstant : ℝ) (hzeta : 0 < zeta) (hK : 0 ≤ retainedConstant) :
    ∃ gain constant : ℝ, 0 < gain ∧ 0 < constant ∧
      ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
        (weights : LocalWeights shape) (tableC tableD : OriginalWindowIndex shape → ℕ → ℂ),
        (∀ j ∈ originalFullWindows fixed (localEpsilon fixed) N, ∀ v,
          v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 →
            ‖tableC j v‖ ≤ 1 ∧ ‖tableD j v‖ ≤ 1) →
        (∀ j ∈ originalDiscardedWindows grid, ∀ v,
          v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 →
            ‖tableC j v‖ = 1 ∧ ‖tableD j v‖ = 1) →
        DilTwoRetainedTest (shape.base fixed.reference.2.1)
          (dilTwoRadixExponent fixed (localEpsilon fixed) N) c d
          (shape.base_ge_two fixed.reference.2.1)
          (tableC ⟨fixed.reference, grid.retainedHeight⟩)
          (tableD ⟨fixed.reference, grid.retainedHeight⟩) (twoCubeCap fixed) (twoCopyCap fixed)
          zeta retainedConstant →
        ∀ (count : ℕ) (data : LocalData shape count), DilTwoHypotheses grid data →
        ∀ (shiftC shiftD : Fin count → LocalLabel shape → ℝ)
          (hpos : ∀ k, 0 < originalInputLength fixed N k)
          (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
          (_ : MeasurableSpace (OriginalUpperHistory fixed N))
          (_ : MeasurableSingletonClass (OriginalUpperHistory fixed N)),
          (∫ point, originalTwoTerminalValue fixed hs grid weights c d tableC tableD data shiftC
              shiftD hQ point.1 point.2.1 point.2.2
            ∂originalExtendedMeasure data hpos (originalUpperJointKernel fixed hs grid weights data hQ)) ≤
            constant * (localRadix fixed (localEpsilon fixed) N : ℝ) ^ (-gain) := by
  have hC : (0 : ℝ) ≤ 2 * c * localBaseCap shape := by positivity
  obtain ⟨gain, constant, hgain, hconstant, hbudget⟩ :=
    exists_uniform_cell_moment_contraction (twoCubeCap fixed) (2 * c * d * twoCopyCap fixed) 1
      (2 * c * localBaseCap shape) fixed.massBound fixed.badBound zeta
      (twoRetainedConstant fixed c retainedConstant)
      hC fixed.massBound_pos.le fixed.badBound_pos.le hzeta
      (twoRetainedConstant_nonneg fixed c hK)
  refine ⟨gain, constant, hgain, hconstant, ?_⟩
  filter_upwards [eventually_original_terminal_two_moment fixed hs hretained c d hd hdc,
    eventually_local_height_cap fixed] with N hmoment hheight
  intro grid weights tableC tableD hbound hunit hretTest count data hh shiftC shiftD hpos hQ _ _
  obtain ⟨event, hmassEvent, hmomentEvent⟩ :=
    hmoment grid weights tableC tableD hbound hunit zeta retainedConstant hK hretTest
      count data hh shiftC shiftD hpos hQ inferInstance inferInstance
  let Omega := OriginalExtendedState fixed N count (OriginalUpperHistory fixed N)
  let measure := originalExtendedMeasure data hpos
    (originalUpperJointKernel fixed hs grid weights data hQ)
  let good : Set Omega := originalExtendedGood data event
  let f : Omega → ℝ := fun point =>
    originalTwoTerminalValue fixed hs grid weights c d tableC tableD data shiftC shiftD hQ
      point.1 point.2.1 point.2.2
  have hf (point : Omega) : 0 ≤ f point ∧ f point ≤ 1 :=
    originalTwoTerminalValue_bounds fixed hs grid weights c d tableC tableD hbound data shiftC
      shiftD hQ point.1 point.2.1 point.2.2
  have hmass : measure.real Set.univ ≤ fixed.massBound := by
    rw [originalExtendedMeasure_mass]
    exact hh.2.1
  have hgood : MeasurableSet good := (Set.toFinite good).measurableSet
  have hbad : measure.real goodᶜ ≤
      fixed.badBound / localRadix fixed (localEpsilon fixed) N := by
    rw [originalExtendedGood_complement_mass]
    exact hmassEvent
  have hcounts := original_lower_population_cards_le (κ := OriginalTerminalCopy fixed) grid
    (fun b => (hheight grid b).1)
  have ha : Fintype.card (OriginalDiscardedPopulation (OriginalTerminalCopy fixed) grid) + 1 ≤
      twoCubeCap fixed := Nat.add_le_add_right hcounts.2 1
  have hr : 2 * c * d * Fintype.card (OriginalRetainedPopulation (OriginalTerminalCopy fixed) grid) ≤
      2 * c * d * twoCopyCap fixed := Nat.mul_le_mul_left _ hcounts.1
  exact hbudget Omega measure hmass f (measurable_of_countable f)
    (fun point => (hf point).1) (fun point => (hf point).2) good hgood
    (localRadix fixed (localEpsilon fixed) N : ℝ)
    (by exact_mod_cast (show 1 ≤ localRadix fixed (localEpsilon fixed) N by omega))
    _ _ ha hr hbad hmomentEvent

/-! ## The unit-ordinary local theorem -/

/-- The closing constant of the two-readout local theorem. -/
def twoClosingConstant {shape : LocalShape} (fixed : LocalFixed shape) (c : ℕ) (K : ℝ) : ℝ :=
  max fixed.massBound (K + (0 + fixed.massBound * originalTwoUpperTotalError fixed c)) +
    fixed.massBound

theorem twoClosingConstant_pos {shape : LocalShape} (fixed : LocalFixed shape) (c : ℕ) (K : ℝ) :
    0 < twoClosingConstant fixed c K := by
  have h := le_max_left fixed.massBound
    (K + (0 + fixed.massBound * originalTwoUpperTotalError fixed c))
  unfold twoClosingConstant
  linarith [fixed.massBound_pos]

/-- Paper, `integer-fixed.tex`: the two-readout quantity has a fixed power
saving when the upper and discarded ordinary tables are unit (adapted copy of
`Local.exists_original_cell_contraction_unit_ordinary` and
`Local.eventually_original_cell_local_from_terminal`). -/
theorem exists_original_two_contraction_unit_ordinary {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree)
    (hretained : fixed.retained = {fixed.reference}) (c d : ℕ) (hd : 1 ≤ d) (hdc : d ≤ c)
    (zeta retainedConstant : ℝ) (hzeta : 0 < zeta) (hK : 0 ≤ retainedConstant) :
    ∃ gain constant : ℝ, 0 < gain ∧ 0 < constant ∧
      ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
        (tableC tableD : OriginalWindowIndex shape → ℕ → ℂ),
        (∀ j ∈ originalFullWindows fixed (localEpsilon fixed) N, ∀ v,
          v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 →
            ‖tableC j v‖ ≤ 1 ∧ ‖tableD j v‖ ≤ 1) →
        (∀ j ∈ originalUpperWindows grid, ∀ v,
          v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 →
            ‖tableC j v‖ = 1 ∧ ‖tableD j v‖ = 1) →
        (∀ j ∈ originalDiscardedWindows grid, ∀ v,
          v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 →
            ‖tableC j v‖ = 1 ∧ ‖tableD j v‖ = 1) →
        DilTwoRetainedTest (shape.base fixed.reference.2.1)
          (dilTwoRadixExponent fixed (localEpsilon fixed) N) c d
          (shape.base_ge_two fixed.reference.2.1)
          (tableC ⟨fixed.reference, grid.retainedHeight⟩)
          (tableD ⟨fixed.reference, grid.retainedHeight⟩) (twoCubeCap fixed) (twoCopyCap fixed)
          zeta retainedConstant →
        ∀ (count : ℕ) (data : LocalData shape count), DilTwoHypotheses grid data →
        ∀ (shiftC shiftD : Fin count → LocalLabel shape → ℝ) (amplitude : Fin count → ℂ),
          (∀ i, ‖amplitude i‖ ≤ 1) →
          dilTwoContractionQuantity fixed (localEpsilon fixed) N c d tableC tableD data shiftC
              shiftD amplitude ≤
            constant * (localRadix fixed (localEpsilon fixed) N : ℝ) ^ (-gain) := by
  obtain ⟨g, K, hg, hK', hterminal⟩ :=
    exists_original_terminal_two_contraction fixed hs hretained c d hd hdc zeta retainedConstant
      hzeta hK
  refine ⟨finalMomentGain g (originalUpperMomentExponent fixed), twoClosingConstant fixed c K,
    finalMomentGain_pos hg (originalUpperMomentExponent_pos fixed),
    twoClosingConstant_pos fixed c K, ?_⟩
  filter_upwards [hterminal, eventually_original_upper_two_moment fixed hs c d hd hdc,
    eventually_original_two_target_initial_integral fixed hs c d,
    eventually_originalInputLength_pos fixed, eventually_originalUpper_radix fixed]
    with N hterm hmoment hvalue hpos hQ
  intro grid tableC tableD hbound hupper hdiscarded hretTest count data hh shiftC shiftD
    amplitude hamp
  let weights : LocalWeights shape := fun _ _ _ => 0
  let historySpace : MeasurableSpace (OriginalUpperHistory fixed N) := ⊤
  have historySingleton : MeasurableSingletonClass (OriginalUpperHistory fixed N) :=
    ⟨fun _ => trivial⟩
  let μ := originalExtendedMeasure data hpos (originalUpperJointKernel fixed hs grid weights data hQ)
  let f (point : OriginalExtendedState fixed N count (OriginalUpperHistory fixed N)) :=
    originalTwoInitialValue fixed hs grid weights c d tableC tableD data shiftC shiftD hQ
      point.1 point.2.1
  have hf (point : OriginalExtendedState fixed N count (OriginalUpperHistory fixed N)) :
      0 ≤ f point ∧ f point ≤ 1 :=
    originalTwoInitialValue_bounds fixed hs grid weights c d tableC tableD hbound data shiftC
      shiftD hQ point.1 point.2.1
  have hm := hmoment grid weights tableC tableD hbound hupper count data hh shiftC shiftD hpos hQ
    inferInstance inferInstance
  have ht := hterm grid weights tableC tableD hbound hdiscarded hretTest count data hh shiftC
    shiftD hpos hQ inferInstance inferInstance
  have hm' : (∫ point, f point ^ originalUpperMomentExponent fixed ∂μ) ≤
      K * (localRadix fixed (localEpsilon fixed) N : ℝ) ^ (-g * (1 : ℝ)) +
        (0 + fixed.massBound * originalTwoUpperTotalError fixed c) /
          localRadix fixed (localEpsilon fixed) N := by
    simp only [mul_one]
    apply hm.trans
    apply (add_le_add ht le_rfl).trans_eq
    ring
  have hv := hvalue grid weights tableC tableD hbound count data hh shiftC shiftD amplitude hamp
    hpos hQ (OriginalUpperHistory fixed N) (originalUpperJointKernel fixed hs grid weights data hQ)
  have hv' : dilTwoContractionQuantity fixed (localEpsilon fixed) N c d tableC tableD data shiftC
      shiftD amplitude ≤
      (∫ point, f point ∂μ) +
        fixed.massBound * (localRadix fixed (localEpsilon fixed) N : ℝ) ^ (-4 : ℝ) := by
    rw [Real.rpow_neg_ofNat, zpow_neg]
    exact hv
  have hmass : μ.real Set.univ ≤ fixed.massBound := by
    rw [originalExtendedMeasure_mass]
    exact hh.2.1
  have h := final_original_contraction μ f (measurable_of_countable f)
    (fun point => (hf point).1) (fun point => (hf point).2)
    (by exact_mod_cast (show 1 ≤ localRadix fixed (localEpsilon fixed) N by omega))
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 2) hg hK'.le
    (add_nonneg le_rfl (mul_nonneg fixed.massBound_pos.le
      (originalTwoUpperTotalError_nonneg fixed c)))
    fixed.massBound_pos.le hmass (originalUpperMomentExponent_pos fixed) hm' hv'
  simpa only [mul_one, twoClosingConstant] using h

/-! ## The nonlinear branch -/

/-- Paper, `integer-fixed.tex` for `s ≥ 2`: the two-readout local theorem at the
nonlinear epsilon, with the caps fixed by the model. -/
theorem twoReadoutNonlinear_holds : TwoReadoutNonlinearStatement := by
  intro shape fixed hs _ _ hretained
  refine ⟨twoCubeCap fixed, twoCopyCap fixed, ?_⟩
  intro c d hd hdc _ _ zeta retainedConstant hzeta hK
  obtain ⟨gain, constant, hgain, hconstant, hlocal⟩ :=
    exists_original_two_contraction_unit_ordinary fixed hs hretained c d hd hdc.le zeta
      retainedConstant hzeta hK
  refine ⟨gain, constant, hgain, hconstant, ?_⟩
  filter_upwards [hlocal, eventually_original_lower_le_upper fixed] with N hlocal hheight
  intro grid tableC tableD hbound htest count data hh shiftC shiftD amplitude hamp
  apply dilTwoContractionQuantity_le_of_unit grid (hheight grid) c d tableC tableD hbound data
    shiftC shiftD amplitude
  intro TC TD hTbound hupper hdiscarded hrefC hrefD
  apply hlocal grid TC TD hTbound hupper hdiscarded _ count data hh shiftC shiftD amplitude hamp
  rw [hrefC, hrefD]
  exact htest

end GelfondSarnak.AutomaticOrbits
