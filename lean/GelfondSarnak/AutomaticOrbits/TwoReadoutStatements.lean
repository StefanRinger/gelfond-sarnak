import GelfondSarnak.AutomaticOrbits.DilationTwoStatements
import GelfondSarnak.Local.RootTestCapTransport
import GelfondSarnak.Transfer.PolynomialRows.LocalEpsilonControl

/-!
# The two branches of the two-readout local theorem and the epsilon cap

Paper, `appendices/integer-fixed.tex`, "Changes to local elimination for two readouts",
Theorem `b:local-window` (`appendices/integer-local.tex`).

The target `DilTwoReadoutLocalStatement` asks, for every cap, for an admissible
`ε ≤ cap`. As in `Local.exists_local_epsilon_le_cap` the proof splits by degree:

* `TwoReadoutNonlinearStatement` (degree `s ≥ 2`): the changed local theorem at the tree
  epsilon `localEpsilon fixed`. The cap is reached by capping only the root-test exponent
  (`withLocalTestCap`), which leaves every radix, height, window, table and quantity unchanged
  ("Choose `ε_0` by the tree", `integer-local.tex`).
* `TwoReadoutAffineStatement` (degree one): the changed local theorem at every smaller positive
  epsilon ("`0 < ε_0 ≤ 10^{-6} Λ_0`", `integer-fixed.tex`).

`dilTwoReadoutLocal_of_branches` proves the statement from the two branches.
-/

set_option autoImplicit false

noncomputable section
open Classical Filter

namespace GelfondSarnak.AutomaticOrbits
open Targets Parameters Local Transfer

/-- The nonlinear branch: Paper, Theorem `b:local-window` with the "Changes to local
elimination for two readouts" (`integer-fixed.tex`) for one model of degree `s ≥ 2`, at
the tree epsilon of the fixed parameters, with caps on the cube dimension and the copy counts
chosen before the multipliers. -/
def TwoReadoutNonlinearStatement : Prop :=
  ∀ (shape : LocalShape) (fixed : LocalFixed shape), 2 ≤ shape.degree →
    shape.groups = 1 → (∀ a, shape.positionCount a = 1) → fixed.retained = {fixed.reference} →
    ∃ cubeCap copyCap : ℕ, DilTwoLocalConclusionAt fixed (localEpsilon fixed) cubeCap copyCap

/-- The affine branch: Paper, `integer-fixed.tex` "For `s=1` take exactly the affine Type I
grid … and `0 < ε_0 ≤ 10^{-6}Λ_0`" with the changed local elimination, at every positive
epsilon below the affine epsilon of the fixed parameters. -/
def TwoReadoutAffineStatement : Prop :=
  ∀ (shape : LocalShape) (fixed : LocalFixed shape), shape.degree = 1 →
    shape.groups = 1 → (∀ a, shape.positionCount a = 1) → fixed.retained = {fixed.reference} →
    ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ localEpsilon fixed →
      ∃ cubeCap copyCap : ℕ, DilTwoLocalConclusionAt fixed epsilon cubeCap copyCap

/-! ## Transport through the root-test cap -/

/-- Paper, `b:sp-powerscales`: the exact affine form of the two-readout tests does not read the
root-test exponent. -/
theorem dilTwoExactAffineForm_withTestCap_iff {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) (cap : ℝ) (hcap : 0 < cap)
    {count : ℕ} (data : LocalData shape count) (slopes : LocalSlopes shape count N) :
    DilTwoExactAffineForm (localGridWithTestCap grid cap hcap) data slopes ↔
      DilTwoExactAffineForm grid data slopes := Iff.rfl

/-- Paper, `b:sp-powerscales`: the tests for the model imply the tests for the capped root
exponent on the same grid, with the same data and slopes. -/
theorem dilTwoHypotheses_withTestCap {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) (cap : ℝ) (hcap : 0 < cap)
    (hN : 1 ≤ N) {count : ℕ} (data : LocalData shape count)
    (hh : DilTwoHypotheses grid data) :
    DilTwoHypotheses (localGridWithTestCap grid cap hcap) data := by
  obtain ⟨hmodel, hmass, hroot, ⟨slopes, hform, hslope⟩, hoffset⟩ := hh
  refine ⟨hmodel, hmass, ?_, ⟨slopes, ?_, ?_⟩, ?_⟩
  · intro index hindex
    exact ⟨(hroot index hindex).1,
      localRootTests_withTestCap grid cap hcap hN (data.datum index) (hroot index hindex).2⟩
  · exact (dilTwoExactAffineForm_withTestCap_iff grid cap hcap data slopes).mpr hform
  · exact (localSlopeTests_withTestCap_iff grid cap hcap data slopes).mpr hslope
  · exact (localOffsetTests_withTestCap_iff grid cap hcap data).mpr hoffset

/-- Paper, `b:sp-powerscales`: the changed local conclusion for the capped root exponent is the
changed local conclusion for the original fixed parameters at the same epsilon. Radices, heights,
windows, tables, the retained test and the quantity are literally unchanged. -/
theorem dilTwoLocalConclusionAt_of_testCap {shape : LocalShape} (fixed : LocalFixed shape)
    {cap epsilon : ℝ} (hcap : 0 < cap) {cubeCap copyCap : ℕ}
    (hlocal : DilTwoLocalConclusionAt (withLocalTestCap fixed cap hcap) epsilon cubeCap copyCap) :
    DilTwoLocalConclusionAt fixed epsilon cubeCap copyCap := by
  intro c d hd hdc hcd hbase zeta retainedConstant hzeta hretained
  obtain ⟨gain, constant, hgain, hconstant, hevent⟩ :=
    hlocal c d hd hdc hcd hbase zeta retainedConstant hzeta hretained
  refine ⟨gain, constant, hgain, hconstant, ?_⟩
  filter_upwards [hevent, eventually_ge_atTop (1 : ℝ)] with N hN hNone
  intro grid tableC tableD hbound htest count data hh shiftC shiftD amplitude hamp
  exact hN (localGridWithTestCap grid cap hcap) tableC tableD hbound htest count data
    (dilTwoHypotheses_withTestCap grid cap hcap hNone data hh) shiftC shiftD amplitude hamp

/-! ## Assembly -/

/-- Paper: the local window theorem for two readouts `cU`, `dU` of one model
(`integer-fixed.tex`) from its nonlinear branch at the tree epsilon and its affine branch
at every smaller epsilon. For degree `s ≥ 2` the cap is reached by capping only the root-test
exponent; in degree one the epsilon is `min(localEpsilon fixed, cap)`. -/
theorem dilTwoReadoutLocal_of_branches (hnonlinear : TwoReadoutNonlinearStatement)
    (haffine : TwoReadoutAffineStatement) : DilTwoReadoutLocalStatement := by
  intro shape fixed hgroups hpositions hretained cap hcap
  by_cases hs : shape.degree = 1
  · have hepsilon : 0 < min (localEpsilon fixed) cap := lt_min (localEpsilon_pos fixed) hcap
    obtain ⟨cubeCap, copyCap, hlocal⟩ :=
      haffine shape fixed hs hgroups hpositions hretained _ hepsilon (min_le_left _ _)
    exact ⟨_, cubeCap, copyCap, hepsilon, min_le_right _ _, hlocal⟩
  · have hdegree : 2 ≤ shape.degree := by have := shape.degree_pos; omega
    let capped := withLocalTestCap fixed cap hcap
    obtain ⟨cubeCap, copyCap, hlocal⟩ :=
      hnonlinear shape capped hdegree hgroups hpositions hretained
    refine ⟨localEpsilon capped, cubeCap, copyCap, localEpsilon_pos capped, ?_, ?_⟩
    · exact (PolynomialRows.localEpsilon_le_testPower capped hdegree).trans (min_le_right _ _)
    · exact dilTwoLocalConclusionAt_of_testCap fixed hcap hlocal

end GelfondSarnak.AutomaticOrbits
