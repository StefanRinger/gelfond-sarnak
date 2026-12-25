module

public import GelfondSarnak.Local.OriginalUpperJoint
public import GelfondSarnak.Local.FinalMomentBudget

@[expose] public section

/-! # The literal original local target after the proved upper moment iteration -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators
namespace GelfondSarnak.Local
open Parameters Targets Probability Filter

/-- The fixed constant after all original upper stages and final Jensen roots. -/
def originalUpperClosingConstant {shape : LocalShape} (fixed : LocalFixed shape) (K B : ℝ) : ℝ :=
  max fixed.massBound (K + (B + fixed.massBound * originalUpperTotalError fixed)) + fixed.massBound

/-- Paper: final roots in b:local-window. The resulting original constant is strictly positive even
if there is no bad-event error. -/
theorem originalUpperClosingConstant_pos {shape : LocalShape} (fixed : LocalFixed shape) (K B : ℝ) :
    0 < originalUpperClosingConstant fixed K B := by
  have h := le_max_left fixed.massBound (K + (B + fixed.massBound * originalUpperTotalError fixed))
  unfold originalUpperClosingConstant
  linarith [fixed.massBound_pos]

/-- Paper: b:sp-iteration and final roots in b:local-window. The local estimate follows from
the terminal lower-population integral bound. The complete actual upper iteration, its
original measure, the amplitude, the substitution error, the fixed counts and the final
roots are treated here. The terminal bound is supplied by the lower elimination
(`Local/LowerCellElimination.lean`). -/
theorem eventually_original_local_from_terminal {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (weights : LocalWeights shape) (count : ℕ) (data : LocalData shape count), LocalHypotheses grid data →
      ∀ (amplitude : Fin count → ℂ), (∀ i, ‖amplitude i‖ ≤ 1) →
      ∀ (hpos : ∀ k, 0 < originalInputLength fixed N k)
        (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
        (_ : MeasurableSpace (OriginalUpperHistory fixed N))
        (_ : MeasurableSingletonClass (OriginalUpperHistory fixed N)),
      ∀ c K B : ℝ, 0 < c → 0 ≤ K → 0 ≤ B →
      ((∫ p, originalUpperTerminalValue fixed hs grid weights data hQ p.1 p.2.1 p.2.2
        ∂originalExtendedMeasure data hpos (originalUpperJointKernel fixed hs grid weights data hQ)) ≤
        K * (localRadix fixed (localEpsilon fixed) N : ℝ) ^
          (-c * carryDefect (shape.base fixed.reference.2.1) (weights fixed.reference.2.1 fixed.reference.2.2)) +
            B / localRadix fixed (localEpsilon fixed) N) →
      localContractionQuantity fixed (localEpsilon fixed) N weights data amplitude ≤
        originalUpperClosingConstant fixed K B * (localRadix fixed (localEpsilon fixed) N : ℝ) ^
          (-finalMomentGain c (originalUpperMomentExponent fixed) *
            carryDefect (shape.base fixed.reference.2.1) (weights fixed.reference.2.1 fixed.reference.2.2)) := by
  filter_upwards [eventually_original_upper_moment fixed hs,
    eventually_original_target_initial_integral fixed hs] with N hmoment hvalue
  intro grid weights count data hh amplitude hamp hpos hQ _ _ c K B hc hK hB hterminal
  let μ := originalExtendedMeasure data hpos (originalUpperJointKernel fixed hs grid weights data hQ)
  let f (p : OriginalExtendedState fixed N count (OriginalUpperHistory fixed N)) :=
    originalUpperInitialValue fixed hs grid weights data hQ p.1 p.2.1
  have hf (p : OriginalExtendedState fixed N count (OriginalUpperHistory fixed N)) : 0 ≤ f p ∧ f p ≤ 1 :=
    originalUpperInitialValue_bounds fixed hs grid weights data hQ p.1 p.2.1
  have hm := hmoment grid weights count data hh hpos hQ inferInstance inferInstance
  have hm' : (∫ p, f p ^ originalUpperMomentExponent fixed ∂μ) ≤
      K * (localRadix fixed (localEpsilon fixed) N : ℝ) ^
        (-c * carryDefect (shape.base fixed.reference.2.1) (weights fixed.reference.2.1 fixed.reference.2.2)) +
        (B + fixed.massBound * originalUpperTotalError fixed) / localRadix fixed (localEpsilon fixed) N := by
    apply hm.trans
    apply (add_le_add hterminal le_rfl).trans_eq
    ring
  have hv := hvalue grid weights count data hh amplitude hamp hpos hQ
    (OriginalUpperHistory fixed N) (originalUpperJointKernel fixed hs grid weights data hQ)
  have hv' : localContractionQuantity fixed (localEpsilon fixed) N weights data amplitude ≤
      (∫ p, f p ∂μ) + fixed.massBound * (localRadix fixed (localEpsilon fixed) N : ℝ) ^ (-4 : ℝ) := by
    rw [Real.rpow_neg_ofNat, zpow_neg]
    exact hv
  have hmass : μ.real univ ≤ fixed.massBound := by
    rw [originalExtendedMeasure_mass]
    exact hh.1
  exact final_original_contraction μ f (measurable_of_countable f) (fun p => (hf p).1) (fun p => (hf p).2)
    (by exact_mod_cast (show 1 ≤ localRadix fixed (localEpsilon fixed) N by omega))
    (carryDefect_nonneg _ _) (carryDefect_le_two _ _) hc hK
    (add_nonneg hB (mul_nonneg fixed.massBound_pos.le (originalUpperTotalError_nonneg fixed)))
    fixed.massBound_pos.le hmass (originalUpperMomentExponent_pos fixed) hm' hv'

end GelfondSarnak.Local
