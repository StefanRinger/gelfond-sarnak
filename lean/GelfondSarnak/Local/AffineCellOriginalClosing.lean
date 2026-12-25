import GelfondSarnak.Local.AffineCellOriginalMoment
import GelfondSarnak.Local.AffineOriginalClosing

/-! # The original affine cell target after its final moment root -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets Probability Filter

/-- Paper: b:sp-formal and b:thm-window-transfer. The unchanged original double mean is
bounded for actual finite cell tables, including vanishing retained cells. -/
theorem originalCellInnerMean_norm_le {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N : ℝ) (table : OriginalWindowIndex shape → ℕ → ℂ)
    (hbound : ∀ j ∈ originalFullWindows fixed epsilon N,
      ∀ v, v < localBaseRadix fixed epsilon N j.1.2.1 → ‖table j v‖ ≤ 1)
    (datum : LocalDatum shape) :
    ‖originalCellInnerMean fixed epsilon N table datum‖ ≤ 1 := by
  rw [originalCellInnerMean_eq_original]
  exact norm_intervalMean_le _ _ _
    (norm_originalCellInnerAt_le_one fixed epsilon N table hbound datum)

/-- Paper: b:sp-formal and b:thm-window-transfer. The original data-only amplitude is
absorbed under exactly the affine original measure. -/
theorem affine_cell_target_initial_integral {shape : LocalShape} (fixed : LocalFixed shape)
    {N : ℝ} (table : OriginalWindowIndex shape → ℕ → ℂ) {count : ℕ}
    (data : LocalData shape count) {delta : Type*} [Fintype delta]
    [MeasurableSpace delta] [MeasurableSingletonClass delta]
    (kernel : Fin count → Fin (localOuterLength N) → FiniteLaw delta)
    (hZ : 0 < localOuterLength N) (amplitude : Fin count → ℂ)
    (hamp : ∀ i, ‖amplitude i‖ ≤ 1) :
    originalCellContractionQuantity fixed (localEpsilon fixed) N table data amplitude ≤
      ∫ point, ‖originalCellInnerMean fixed (localEpsilon fixed) N table (data.datum point.1)‖
        ∂affineExtendedMeasure data kernel := by
  rw [affineExtendedMeasure_data_integral data kernel hZ
    (fun i => ‖originalCellInnerMean fixed (localEpsilon fixed) N table (data.datum i)‖)]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (data.mass_nonneg i)
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (hamp i) (norm_nonneg _)).trans_eq (one_mul _)

/-- Paper: b:sp-iteration, final roots in b:local-window and b:thm-window-transfer. The
literal original affine local target follows from its lower terminal
integral under the same actual selected pair kernel. The upper estimate,
original measure, amplitude and uniform final exponent are all proved. -/
theorem eventually_affine_cell_local_from_terminal {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : shape.degree = 1) :
    ∀ᶠ N : ℝ in atTop, ∀ (hN : 1 ≤ N)
      (grid : LocalGrid fixed (localEpsilon fixed) N) (table : OriginalWindowIndex shape → ℕ → ℂ)
      (hbound : ∀ j ∈ originalFullWindows fixed (localEpsilon fixed) N,
        ∀ v, v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 → ‖table j v‖ ≤ 1)
      (hunit : ∀ j ∈ originalUpperWindows grid,
        ∀ v, v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 → ‖table j v‖ = 1)
      (count : ℕ) (data : LocalData shape count) (hh : LocalHypotheses grid data)
      (amplitude : Fin count → ℂ) (hamp : ∀ i, ‖amplitude i‖ ≤ 1)
      (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
      (hfallback : originalUpperFallback grid ∈ originalUpperWindows grid),
    let a := originalUpperDirections fixed 0
    let kernel := affineOriginalPairKernel grid data hs (fun i hi => (hh.2.1 i hi).2) hQ a
      (originalUpperFallback grid) hfallback
    ∀ c K B : ℝ, 0 < c → 0 ≤ K → 0 ≤ B →
    ((∫ p, affineOriginalCellPairTerminal fixed grid table (data.datum p.1) p.2.2 (p.2.1.val : ℤ)
      ∂affineExtendedMeasure data kernel) ≤
      K * (localRadix fixed (localEpsilon fixed) N : ℝ) ^
        (-c * (1 : ℝ)) +
          B / localRadix fixed (localEpsilon fixed) N) →
    originalCellContractionQuantity fixed (localEpsilon fixed) N table data amplitude ≤
      affineOriginalClosingConstant fixed K B * (localRadix fixed (localEpsilon fixed) N : ℝ) ^
        (-finalMomentGain c (2 ^ a) * (1 : ℝ)) := by
  filter_upwards [eventually_affine_original_cell_moment fixed hs] with N hmoment
  intro hN grid table hbound hunit count data hh amplitude hamp hQ hfallback
  dsimp only
  intro c K B hc hK hB hterminal
  let a := originalUpperDirections fixed 0
  let kernel := affineOriginalPairKernel grid data hs (fun i hi => (hh.2.1 i hi).2) hQ a
    (originalUpperFallback grid) hfallback
  let μ := affineExtendedMeasure data kernel
  let f (p : AffineExtendedState N count (AffineOriginalPairs fixed N)) :=
    ‖originalCellInnerMean fixed (localEpsilon fixed) N table (data.datum p.1)‖
  have hZ : 0 < localOuterLength N := affineOriginalPoolLength_pos fixed hN 1
  have hm := hmoment hN grid table hbound hunit count data (fun i hi => (hh.2.1 i hi).2) hh.1 hQ hfallback
  have hm' : (∫ p, f p ^ (2 ^ a) ∂μ) ≤
      K * (localRadix fixed (localEpsilon fixed) N : ℝ) ^
        (-c * (1 : ℝ)) +
        (B + fixed.massBound * affineOriginalUpperError fixed a) / localRadix fixed (localEpsilon fixed) N := by
    apply hm.trans
    apply (add_le_add hterminal le_rfl).trans_eq
    ring
  have hmass : μ.real univ ≤ fixed.massBound := by
    rw [affineExtendedMeasure_mass data kernel hZ]
    exact hh.1
  have hv := affine_cell_target_initial_integral fixed table data kernel hZ amplitude hamp
  apply hv.trans
  exact final_original_moment_contraction μ f (measurable_of_countable f) (fun _ => norm_nonneg _)
    (fun p => originalCellInnerMean_norm_le fixed (localEpsilon fixed) N table hbound (data.datum p.1))
    (by exact_mod_cast (show 1 ≤ localRadix fixed (localEpsilon fixed) N by omega))
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 2) hK
    (add_nonneg hB (mul_nonneg fixed.massBound_pos.le (affineOriginalUpperError_nonneg fixed a)))
    hmass (pow_pos (by decide : 0 < 2) a) hm'

end GelfondSarnak.Local
