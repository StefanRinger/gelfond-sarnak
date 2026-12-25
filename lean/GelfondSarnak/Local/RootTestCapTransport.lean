import GelfondSarnak.Transfer.PolynomialCappedFixed
import GelfondSarnak.Local.ConclusionQuantifiers

/-! # Transport through an actual cap on the root-test exponent

Only the root frequency exponent is decreased. At a fixed epsilon the
original radices, heights, product moduli, measures and local quantities
remain literal. For N at least one the original nonlinear root tests
include the smaller frequency range. The other three tests are unchanged.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace GelfondSarnak.Local
open Parameters Targets Transfer

/-- Repack the unchanged actual grid after capping only the root-test
frequency exponent. No original height or modulus is reconstructed. -/
def localGridWithTestCap {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)
    (cap : ℝ) (hcap : 0 < cap) : LocalGrid (withLocalTestCap fixed cap hcap) epsilon N where
  lowerHeight := grid.lowerHeight
  lowerHeight_pos := grid.lowerHeight_pos
  lowerHeight_near := grid.lowerHeight_near
  retainedHeight := grid.retainedHeight
  retainedHeight_pos := grid.retainedHeight_pos
  retainedHeight_le := grid.retainedHeight_le
  commonModulus := grid.commonModulus
  commonModulus_pos := grid.commonModulus_pos
  lowerModulus_dvd := grid.lowerModulus_dvd

/-- Paper: b:sp-root, b:sp-powerscales. Capping
the test exponent leaves every actual root expression exactly unchanged. -/
theorem localRootExpression_withTestCap {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) (cap : ℝ) (hcap : 0 < cap)
    (datum : LocalDatum shape) (group : Fin shape.groups) (a : Fin shape.baseCount)
    (height : ℕ) (k l : ℤ) :
    localRootExpression (localGridWithTestCap grid cap hcap) datum group a height k l =
      localRootExpression grid datum group a height k l := rfl

/-- Paper: b:sp-root, b:sp-powerscales. The original
root tests imply the capped tests at every original scale at least one.
The affine branch is identical; the nonlinear branch tests a smaller
frequency box with the same original N^(-1/2) lower bound. -/
theorem localRootTests_withTestCap {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) (cap : ℝ) (hcap : 0 < cap)
    (hN : 1 ≤ N) (datum : LocalDatum shape) (hroot : LocalRootTests grid datum) :
    LocalRootTests (localGridWithTestCap grid cap hcap) datum := by
  by_cases hs : shape.degree = 1
  · rw [LocalRootTests, if_pos hs] at hroot ⊢
    exact hroot
  · rw [LocalRootTests, if_neg hs] at hroot ⊢
    intro group a height hlower hupper k l hk hl hlBound
    have hfrequency : Real.rpow N (withLocalTestCap fixed cap hcap).testPower ≤
        Real.rpow N fixed.testPower :=
      Real.rpow_le_rpow_of_exponent_le hN (min_le_left _ _)
    exact hroot group a height hlower hupper k l
      (hk.trans hfrequency) hl (hlBound.trans hfrequency)

/-- Paper: b:sp-lowform, b:sp-powerscales. The
actual affine-form test does not read the root frequency exponent. -/
theorem localAffineForm_withTestCap_iff {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) (cap : ℝ) (hcap : 0 < cap)
    {count : ℕ} (data : LocalData shape count) (slopes : LocalSlopes shape count N) :
    LocalAffineForm (localGridWithTestCap grid cap hcap) data slopes ↔
      LocalAffineForm grid data slopes := Iff.rfl

/-- Paper: b:sp-marg, b:sp-mix, b:sp-powerscales.
The complete lower-slope test and its original bad event are identical
after capping only the root frequency exponent. -/
theorem localSlopeTests_withTestCap_iff {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) (cap : ℝ) (hcap : 0 < cap)
    {count : ℕ} (data : LocalData shape count) (slopes : LocalSlopes shape count N) :
    LocalSlopeTests (localGridWithTestCap grid cap hcap) data slopes ↔
      LocalSlopeTests grid data slopes := Iff.rfl

/-- Paper: b:sp-base, b:sp-powerscales. Every
original offset marginal and its mass bound are unchanged by the cap. -/
theorem localOffsetTests_withTestCap_iff {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) (cap : ℝ) (hcap : 0 < cap)
    {count : ℕ} (data : LocalData shape count) :
    LocalOffsetTests (localGridWithTestCap grid cap hcap) data ↔
      LocalOffsetTests grid data := Iff.rfl

/-- Paper: b:local-window, b:sp-powerscales. All
four actual original tests imply the hypotheses for the capped fixed
parameters on the same grid, with the same data, slopes and mass bounds. -/
theorem localHypotheses_withTestCap {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) (cap : ℝ) (hcap : 0 < cap)
    (hN : 1 ≤ N) {count : ℕ} (data : LocalData shape count)
    (hh : LocalHypotheses grid data) :
    LocalHypotheses (localGridWithTestCap grid cap hcap) data := by
  obtain ⟨hmass, hroot, ⟨slopes, hform, hslope⟩, hoffset⟩ := hh
  refine ⟨hmass, ?_, ⟨slopes, ?_, ?_⟩, ?_⟩
  · intro index hindex
    exact ⟨(hroot index hindex).1,
      localRootTests_withTestCap grid cap hcap hN (data.datum index) (hroot index hindex).2⟩
  · exact (localAffineForm_withTestCap_iff grid cap hcap data slopes).mpr hform
  · exact (localSlopeTests_withTestCap_iff grid cap hcap data slopes).mpr hslope
  · exact (localOffsetTests_withTestCap_iff grid cap hcap data).mpr hoffset

/-- Paper: b:local-window, b:sp-powerscales. The
actual local contraction quantity is independent of the root-test cap,
including the original data-measurable amplitude and both intervals. -/
theorem localContractionQuantity_withTestCap {shape : LocalShape} (fixed : LocalFixed shape)
    (cap : ℝ) (hcap : 0 < cap) (epsilon N : ℝ) (weights : LocalWeights shape)
    {count : ℕ} (data : LocalData shape count) (amplitude : Fin count → ℂ) :
    localContractionQuantity (withLocalTestCap fixed cap hcap) epsilon N weights data amplitude =
      localContractionQuantity fixed epsilon N weights data amplitude := rfl

/-- Paper: b:local-window, b:sp-powerscales. A complete
local conclusion for the capped root-test exponent proves the complete
conclusion for the original fixed parameters at exactly the same epsilon.
The natural threshold is retained and already guarantees N at least one. -/
theorem localConclusionAtEpsilon_of_testCap {shape : LocalShape} (fixed : LocalFixed shape)
    {cap epsilon : ℝ} (hcap : 0 < cap)
    (hlocal : LocalConclusionAtEpsilon (withLocalTestCap fixed cap hcap) epsilon) :
    LocalConclusionAtEpsilon fixed epsilon := by
  obtain ⟨c, C, N₀, hepsilon, hc, hC, hN₀, hlocal⟩ := hlocal
  refine ⟨c, C, N₀, hepsilon, hc, hC, hN₀, ?_⟩
  intro N hN
  have hNlower : (1 : ℝ) ≤ N :=
    (by exact_mod_cast (show 1 ≤ N₀ by omega) : (1 : ℝ) ≤ (N₀ : ℝ)).trans hN
  obtain ⟨hradix, hbound⟩ := hlocal N hN
  refine ⟨hradix, ?_⟩
  intro grid weights hw count data hh amplitude hamp
  exact hbound (localGridWithTestCap grid cap hcap) weights hw count data
    (localHypotheses_withTestCap grid cap hcap hNlower data hh) amplitude hamp

end GelfondSarnak.Local
