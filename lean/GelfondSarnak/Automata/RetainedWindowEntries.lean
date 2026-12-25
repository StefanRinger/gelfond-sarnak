import GelfondSarnak.Automata.WindowFiniteMeasure
import GelfondSarnak.Targets.WindowTransfer

/-!
# Actual automaton entries in the shared retained-window interface

Every copied retained label keeps its exact static conjugation, original height and original offset.
The correlation in the window-transfer theorem is identified with the Haar correlation bounded in
Lemma `b:finite-window`. The data measure stays finite and unnormalized throughout this
substitution.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical MeasureTheory MeasureTheory.Measure
open Targets Local Parameters
open scoped BigOperators

/-- The literal copied cell table, with its original upper-copy parity. -/
def retainedCellTable {shape : LocalShape} {fixed : LocalFixed shape} {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N)
    (cell : LocalLabel shape → ℕ → ℕ → ℂ)
    (index : WindowRetainedIndex grid) (value : ℕ) : ℂ :=
  let pair := retainedPopulationEnum (WindowTerminalCopy fixed) grid index
  conjugatePow
    (upperPatternCopies (originalUpperDirections fixed) (originalUpperStageCount fixed)
      pair.1).parity (cell pair.2.val.1 pair.2.val.2 value)

/-- Paper: b:aut-comparison, b:thm-window-transfer. The copied retained product is exactly the Haar
product of the original copied tables. -/
theorem windowRetainedProduct_eq_haarCellProduct
    {shape : LocalShape} {fixed : LocalFixed shape} {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N)
    (cell : LocalLabel shape → ℕ → ℕ → ℂ) (offset : WindowRetainedIndex grid → ℝ) :
    windowRetainedProduct grid cell offset =
      haarCellProduct (AddMonoidHom.id UnitAddCircle)
        (localRadix fixed (localEpsilon fixed) N) (retainedCellTable grid cell) offset := by
  rfl

/-- Paper: b:aut-comparison, b:thm-window-transfer. The shared
retained correlation is exactly the actual norm-averaged Haar cube,
with the original discarded-population cube dimension. -/
theorem windowRetainedCorrelation_eq_functionWindowCorrelation
    {shape : LocalShape} {fixed : LocalFixed shape} {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N)
    (cell : LocalLabel shape → ℕ → ℕ → ℂ) (offset : WindowRetainedIndex grid → ℝ) :
    windowRetainedCorrelation grid cell offset =
      functionWindowCorrelation (volume : Measure UnitAddCircle)
        (haarCellProduct (AddMonoidHom.id UnitAddCircle)
          (localRadix fixed (localEpsilon fixed) N) (retainedCellTable grid cell) offset)
        (windowLowerCubeSize grid) := by
  rfl

/-- Paper: b:aut-offset-law, b:thm-window-transfer. At the full
original modulus, the interface residue is exactly the literal bounded
window readout, including all endpoints. -/
theorem windowResiduesModulo_self {s Q : ℕ} (hQ : 0 < Q) (offset : Fin s → ℝ) :
    windowResiduesModulo hQ Q offset = windowOffsetResidues hQ offset := by
  funext j
  apply Fin.ext
  exact Nat.mod_eq_of_lt (windowReadout_lt hQ (offset j))

/-- Paper: b:aut-offset-law. Equality casts preserve the literal
bounded offset readout and its original representative. -/
theorem windowOffsetResidues_cast {s Q T : ℕ} (hQT : Q = T)
    (hQ : 0 < Q) (hT : 0 < T) (offset : Fin s → ℝ) (j : Fin s) :
    Fin.cast hQT (windowOffsetResidues hQ offset j) = windowOffsetResidues hT offset j := by
  subst T
  rfl

/-- Paper: b:aut-comparison, b:thm-window-transfer. Actual
copied ordinary or centered automaton entries satisfy the exact shared
retained-window test, with the original finite data measure, mass bound
and individual event marginals. The hypotheses identify the finite
tables and actual incoming images, rather than assume any estimate. -/
theorem windowRetainedTest_of_automataEntries
    {shape : LocalShape} {fixed : LocalFixed shape} {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N)
    (cell : LocalLabel shape → ℕ → ℕ → ℂ)
    {q : ℕ} (hq : 2 ≤ q)
    {S : WindowRetainedIndex grid → Type*}
    [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
    {M : ∀ j, Automaton q (S j)} (frames : ∀ j, ResetFrame (M j))
    (data : WindowContractionData frames hq (windowRetainedReference grid) (windowLowerCubeSize grid))
    (centered : WindowRetainedIndex grid → Bool)
    (hcentered : centered (windowRetainedReference grid) = true)
    (parity : WindowRetainedIndex grid → ℕ)
    (incoming outgoing : ∀ j, Automaton.ImageState (S := S j))
    (history : ∀ j, ∃ word, (M j).image Finset.univ word = (incoming j).val.1)
    (length : ℕ) (hQ : localRadix fixed (localEpsilon fixed) N = q ^ length)
    (hcell : ∀ j value, retainedCellTable grid cell j value =
      (frames j).windowEntryTable hq (centered j) (parity j) (incoming j) (outgoing j) length value) :
    WindowRetainedTest grid cell data.saving
      (max fixed.massBound (2 * originalOffsetArcConstant fixed.offsetBound fixed.massBound) *
        data.constant) := by
  intro Ω _ _ _ μ _ hmass E offset hoffset hbound
  have hqpow : 0 < q ^ length := pow_pos (by omega) length
  have hbound' : ∀ j, j ≠ windowRetainedReference grid →
      OriginalMarginalBound μ E
        (fun point => windowOffsetResidues hqpow (offset point) j)
        (2 * originalOffsetArcConstant fixed.offsetBound fixed.massBound) := by
    intro j hj
    have h := hbound j hj
    simp_rw [windowResiduesModulo_self] at h
    have hc := originalMarginalBound_finCast μ E hQ
      (fun point => windowOffsetResidues (localRadix_positive fixed (localEpsilon fixed) N)
        (offset point) j) _ h
    simpa only [windowOffsetResidues_cast hQ _ hqpow] using hc
  have h := data.integral_circle_finite_bound μ E centered hcentered parity incoming outgoing
    history length offset hoffset (fun j _ => measurable_of_finite _)
    fixed.massBound hmass (2 * originalOffsetArcConstant fixed.offsetBound fixed.massBound) hbound'
  have htable : retainedCellTable grid cell =
      (fun j => (frames j).windowEntryTable hq (centered j) (parity j)
        (incoming j) (outgoing j) length) := by
    funext j value
    exact hcell j value
  simp_rw [windowRetainedCorrelation_eq_functionWindowCorrelation, htable, hQ]
  simpa only [Nat.cast_pow, Real.rpow_eq_pow] using h

end
end GelfondSarnak.Automata
