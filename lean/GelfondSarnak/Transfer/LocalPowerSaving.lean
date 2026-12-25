module

public import GelfondSarnak.Local.LocalWindowTheorem
public import GelfondSarnak.Transfer.OriginalPairData

@[expose] public section

/-! # The proved local theorem gives power saving at the original scale -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Targets Parameters Local Filter

/-- Paper: b:sp-trans. The literal selected radix lower bound
turns its local defect exponent into a positive exponent of N. The
statement also includes zero defect without division by the defect. -/
theorem local_radix_powerSaving_le {shape : LocalShape} (fixed : LocalFixed shape)
    {N c defect : ℝ} (hN : 0 < N) (hc : 0 ≤ c) (hdefect : 0 ≤ defect)
    (hQ : N ^ (localEpsilon fixed / 2) ≤ (localRadix fixed (localEpsilon fixed) N : ℝ)) :
    (localRadix fixed (localEpsilon fixed) N : ℝ) ^ (-c * defect) ≤
      N ^ (-((localEpsilon fixed / 2) * c) * defect) := by
  have h := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hN _) hQ
    (show -c * defect ≤ 0 by nlinarith)
  rw [← Real.rpow_mul hN.le] at h
  convert h using 1 <;> congr 1 <;> ring

/-- Paper: b:sp-trans, b:local-window. The proved full local theorem
has a positive power saving in the actual ambient scale N, uniform in
all original weights, grids, data spaces and data-measurable amplitudes. -/
theorem eventually_local_power_saving {shape : LocalShape} (fixed : LocalFixed shape) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ N : ℝ in atTop,
      ∀ (grid : LocalGrid fixed (localEpsilon fixed) N) (weights : LocalWeights shape),
        (∀ (a : Fin shape.baseCount) (j : Fin (shape.positionCount a)), weights a j 0 = 0) →
      ∀ (count : ℕ) (data : LocalData shape count), LocalHypotheses grid data →
      ∀ amplitude : Fin count → ℂ, (∀ i, ‖amplitude i‖ ≤ 1) →
        localContractionQuantity fixed (localEpsilon fixed) N weights data amplitude ≤
          C * N ^ (-c * carryDefect (shape.base fixed.reference.2.1)
            (weights fixed.reference.2.1 fixed.reference.2.2)) := by
  obtain ⟨c, C, hc, hC, hbound⟩ := (local_at_original_epsilon fixed).eventual
  refine ⟨(localEpsilon fixed / 2) * c, C,
    mul_pos (div_pos (localEpsilon_pos fixed) (by norm_num)) hc, hC, ?_⟩
  filter_upwards [hbound, eventual_local_radix_bounds fixed, eventually_gt_atTop (0 : ℝ)]
    with N hbound hradix hN
  intro grid weights hw count data hdata amplitude hamp
  have hQ : N ^ (localEpsilon fixed / 2) ≤ (localRadix fixed (localEpsilon fixed) N : ℝ) :=
    (hradix.2 fixed.reference.2.1).1.trans (by
      exact_mod_cast localBaseRadix_le_selected fixed (localEpsilon fixed) N fixed.reference.2.1)
  exact (hbound grid weights hw count data hdata amplitude hamp).trans
    (mul_le_mul_of_nonneg_left (local_radix_powerSaving_le fixed hN hc.le (carryDefect_nonneg _ _) hQ) hC.le)

/-- Paper: b:sp-trans. Substituting the actual transfer scale
N=Y^zeta preserves the original center/draw weights and gives a positive
power saving in Y. The threshold is chosen before all original finite
data and amplitudes. -/
theorem eventually_original_pair_power_saving {shape : LocalShape} (fixed : LocalFixed shape)
    {zeta : ℝ} (hzeta : 0 < zeta) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ (grid : LocalGrid fixed (localEpsilon fixed) (Y ^ zeta)) (weights : LocalWeights shape),
        (∀ (a : Fin shape.baseCount) (j : Fin (shape.positionCount a)), weights a j 0 = 0) →
      ∀ (K U : ℕ) (outer : Fin K → ℝ) (houter : ∀ n, 0 ≤ outer n)
        (weight : Fin K → Fin U → ℝ) (hweight : ∀ n u, 0 ≤ weight n u)
        (datum : Fin K → Fin U → LocalDatum shape),
        LocalHypotheses grid (originalPairData outer houter weight hweight datum) →
      ∀ amplitude : Fin K → Fin U → ℂ, (∀ n u, ‖amplitude n u‖ ≤ 1) →
        (∑ n, outer n * ((∑ u, weight n u *
          ‖amplitude n u * localInnerMean fixed (localEpsilon fixed) (Y ^ zeta) weights (datum n u)‖) / U)) ≤
          C * Y ^ (-c * carryDefect (shape.base fixed.reference.2.1)
            (weights fixed.reference.2.1 fixed.reference.2.2)) := by
  obtain ⟨c, C, hc, hC, hbound⟩ := eventually_local_power_saving fixed
  refine ⟨zeta * c, C, mul_pos hzeta hc, hC, ?_⟩
  filter_upwards [(tendsto_rpow_atTop hzeta).eventually hbound,
    eventually_ge_atTop (0 : ℝ)] with Y hbound hY
  intro grid weights hw K U outer houter weight hweight datum hdata amplitude hamp
  have h := hbound grid weights hw _ (originalPairData outer houter weight hweight datum) hdata
    (fun i => amplitude (originalPairEnumeration K U i).1 (originalPairEnumeration K U i).2)
    (fun i => hamp _ _)
  rw [originalPairData_contraction, ← Real.rpow_mul hY] at h
  convert h using 1 <;> congr 2 <;> ring

end GelfondSarnak.Transfer
