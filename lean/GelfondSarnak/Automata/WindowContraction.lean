import GelfondSarnak.Automata.WindowRawEntryDecay
import GelfondSarnak.Automata.WindowMomentPower

/-!
# The actual centered window on an arbitrary probability Haar model

The finite-state construction supplies all constants before the window
length, tracked entries, offsets, event and Haar model. Equality casts
only identify the literal low/high modulus with the original modulus.
The original event marginal is preserved exactly by that identification.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical MeasureTheory MeasureTheory.Measure

/-- The original digit modulus is exactly the product at the low-half cut. -/
theorem windowPowerSplit (q length : ℕ) :
    q ^ length = q ^ (length / 2) * q ^ (length - length / 2) := by
  rw [← pow_add, Nat.add_sub_of_le (Nat.div_le_self length 2)]

/-- Paper: b:aut-offset-law. An equality cast preserves the original
event marginal and its exact constant. -/
theorem originalMarginalBound_finCast {Ω : Type*} [MeasurableSpace Ω]
    {Q T : ℕ} (μ : Measure Ω) (E : Set Ω) (hQT : Q = T)
    (D : Ω → Fin Q) (C : ℝ) (hbound : OriginalMarginalBound μ E D C) :
    OriginalMarginalBound μ E (fun x => Fin.cast hQT (D x)) C := by
  subst T
  exact hbound

/-- Paper: b:aut-offset-law. Increasing the numerical marginal
constant leaves the event and the original residue fibers unchanged. -/
theorem originalMarginalBound_mono_constant {Ω : Type*} [MeasurableSpace Ω]
    {Q : ℕ} (μ : Measure Ω) (E : Set Ω) (D : Ω → Fin Q)
    {C C' : ℝ} (hCC' : C ≤ C') (hbound : OriginalMarginalBound μ E D C) :
    OriginalMarginalBound μ E D C' := by
  intro v
  exact (hbound v).trans (div_le_div_of_nonneg_right hCC' (Nat.cast_nonneg Q))

namespace ResetFrame

variable {q : ℕ} {S O : Type*} [Fintype S] [DecidableEq S] [Fintype O]
  {M : Automaton q S} (F : ResetFrame M)
  {Sf : O → Type*} [∀ o, Fintype (Sf o)] [∀ o, DecidableEq (Sf o)]
  {Mf : (o : O) → Automaton q (Sf o)} (Ff : (o : O) → ResetFrame (Mf o))

/-- Paper: b:finite-window. Equality of finite input moduli leaves
the complete actual raw entry average unchanged. -/
theorem entryAverage_cast_modulus {a R T : ℕ} (hq : 2 ≤ q)
    (centered : O → Bool) (length : ℕ) (hRT : R = T)
    (state : F.EntryConfiguration Ff a) (D : O → Fin R)
    (outgoing : Automaton.ImageState (S := S))
    (outgoingf : (o : O) → Automaton.ImageState (S := Sf o)) :
    F.entryAverage Ff hq centered length state (fun o => Fin.cast hRT (D o))
      outgoing outgoingf = F.entryAverage Ff hq centered length state D outgoing outgoingf := by
  subst T
  rfl

end ResetFrame

variable {q s : ℕ} {S : Fin s → Type*}
  [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
  {M : ∀ j, Automaton q (S j)} (frames : ∀ j, ResetFrame (M j))

/-- Constructed constants and the proved actual raw-entry estimate.
The existence theorem below constructs every field from finite automata. -/
structure WindowContractionData (hq : 2 ≤ q) (selected : Fin s) (n : ℕ) where
  scales : FiniteWindowScales frames hq selected (n + 1)
  gap : ℝ
  gap_pos : 0 < gap
  gap_cap : (s : ℝ) * gap ≤ 1
  resetSaving : ℝ
  resetSaving_pos : 0 < resetSaving
  resetConstant : ℝ
  resetConstant_pos : 0 < resetConstant
  raw_bound : ∀ (length : ℕ)
    (D : Fin s → Fin (q ^ (length / 2) * q ^ (length - length / 2)))
    (centered : {j : Fin s // j ≠ selected} → Bool)
    (state : (frames selected).EntryConfiguration
      (fun j : {j : Fin s // j ≠ selected} => frames j.val) (n + 1)),
    ResetFrame.EntryConfiguration.Reachable (frames selected)
      (fun j : {j : Fin s // j ≠ selected} => frames j.val) state →
    ∀ (outgoing : Automaton.ImageState (S := S selected))
      (outgoingf : (j : {j : Fin s // j ≠ selected}) → Automaton.ImageState (S := S j.val)),
      Real.sqrt ‖(frames selected).entryAverage
        (fun j : {j : Fin s // j ≠ selected} => frames j.val) hq centered length state
        (fun j => D j.val) outgoing outgoingf‖ ≤
      resetConstant * ((q : ℝ) ^ length) ^ (-resetSaving) +
        automataOffsetMomentMajorant (m := halfWindowBlockCount length scales.blockLength)
          (pow_pos (by omega : 0 < q) scales.blockLength) selected scales.badSet
          (fun j => (finLowHighEquiv (q ^ (length / 2)) (q ^ (length - length / 2))
            (pow_pos (by omega : 0 < q) (length / 2)) (D j)).2) gap

/-- Paper: b:finite-window. The actual finite automata construct all uniform window
constants and their raw-entry estimate. -/
theorem exists_windowContractionData (hq : 2 ≤ q) (selected : Fin s) (n : ℕ) :
    Nonempty (WindowContractionData frames hq selected n) := by
  obtain ⟨scales⟩ := (frames selected).exists_windowScaleParameters
    (fun j : {j : Fin s // j ≠ selected} => frames j.val) hq (n + 1)
  obtain ⟨gap, kappa, K, hg, hsg, _hg1, hkappa, hK, hraw⟩ :=
    FiniteWindowScales.exists_uniform_rawEntry_moment_bound scales (by omega)
  exact ⟨⟨scales, gap, hg, hsg, kappa, hkappa, K, hK, hraw⟩⟩

namespace WindowContractionData

variable {frames} {hq : 2 ≤ q} {selected : Fin s} {n : ℕ}
  (data : WindowContractionData frames hq selected n)

/-- The actual upper offset, retaining the original low/high residue law. -/
def upperOffset (length : ℕ) (d : Fin (q ^ length)) : Fin (q ^ (length - length / 2)) :=
  (finLowHighEquiv (q ^ (length / 2)) (q ^ (length - length / 2))
    (pow_pos (by omega : 0 < q) (length / 2))
    (Fin.cast (windowPowerSplit q length) d)).2

/-- The explicit pointwise majorant at the original full window scale. -/
def majorant (length : ℕ) (D : Fin s → Fin (q ^ length)) : ℝ :=
  data.resetConstant * ((q : ℝ) ^ length) ^ (-data.resetSaving) +
    automataOffsetMomentMajorant (m := halfWindowBlockCount length data.scales.blockLength)
      (pow_pos (by omega : 0 < q) data.scales.blockLength) selected data.scales.badSet
      (fun j => upperOffset (hq := hq) length (D j)) data.gap

/-- The saving is chosen before all lengths, entries and probability models. -/
def saving : ℝ :=
  halfWindowSaving q data.scales.blockLength data.resetSaving data.gap

/-- The constant is chosen before all lengths, entries and probability models. -/
def constant : ℝ := data.resetConstant + Real.exp (3 * data.gap / 8)

/-- Paper: b:finite-window. The constructed window saving is positive. -/
theorem saving_pos : 0 < data.saving :=
  halfWindowSaving_pos hq data.scales.blockLength_pos data.resetSaving_pos data.gap_pos

/-- Paper: b:finite-window. The constructed window constant is positive. -/
theorem constant_pos : 0 < data.constant :=
  add_pos data.resetConstant_pos (Real.exp_pos _)

/-- Paper: b:finite-window. The original-offset majorant is nonnegative. -/
theorem majorant_nonneg (length : ℕ) (D : Fin s → Fin (q ^ length)) :
    0 ≤ data.majorant length D := by
  exact add_nonneg (mul_nonneg data.resetConstant_pos.le (Real.rpow_nonneg (by positivity) _))
    (automataOffsetMomentMajorant_nonneg _ _ _ _ _)

/-- Paper: b:finite-window. The actual Haar window correlation
obeys the constructed raw-entry majorant, uniformly in every tracked
incoming image history and every outgoing pair. -/
theorem correlation_le_majorant
    {Group : Type*} [AddCommGroup Group] [MeasurableSpace Group]
    [MeasurableAdd Group] [MeasurableAdd₂ Group]
    (measure : Measure Group) [IsProbabilityMeasure measure] [IsAddLeftInvariant measure]
    (centered : Fin s → Bool) (hcentered : centered selected = true)
    (parity : Fin s → ℕ) (incoming outgoing : ∀ j, Automaton.ImageState (S := S j))
    (history : ∀ j, ∃ word, (M j).image Finset.univ word = (incoming j).val.1)
    (length : ℕ) (embedding : Group →+ UnitAddCircle) (hmeasurable : Measurable embedding)
    (offset : Fin s → ℝ) (hoffset : offset selected = 0)
    (shift : Fin (q ^ length) → Group)
    (hshift : ∀ u, embedding (shift u) =
      (((u.val : ℝ) / (q ^ length : ℕ) : ℝ) : UnitAddCircle)) :
    functionWindowCorrelation measure
      (haarCellProduct embedding (q ^ length)
        (fun j => (frames j).windowEntryTable hq (centered j) (parity j)
          (incoming j) (outgoing j) length) offset) n ≤
      data.majorant length (windowOffsetResidues (pow_pos (by omega : 0 < q) length) offset) := by
  let D := windowOffsetResidues (pow_pos (by omega : 0 < q) length) offset
  apply haarWindowEntryCorrelation_le_of_entryBound frames measure hq selected
    centered hcentered parity incoming outgoing length embedding hmeasurable
    offset hoffset shift hshift _ (data.majorant_nonneg length D)
  intro carry
  have hraw := data.raw_bound length (fun j => Fin.cast (windowPowerSplit q length) (D j))
    (fun j => centered j.val) (windowEntryConfiguration frames selected incoming carry)
    (windowEntryConfiguration_reachable frames selected incoming history carry)
    (outgoing selected) (fun j => outgoing j.val)
  rw [(frames selected).entryAverage_cast_modulus
    (fun j : {j : Fin s // j ≠ selected} => frames j.val) hq (fun j => centered j.val)
    length (windowPowerSplit q length)] at hraw
  exact hraw

/-- Paper: b:finite-window. The original-event integral of the
explicit pointwise majorant has the constructed positive power saving.
Its constant uses the original marginal constant, enlarged only to one. -/
theorem integral_majorant_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Set Ω) (length : ℕ)
    (D : Ω → Fin s → Fin (q ^ length))
    (hD : ∀ j, j ≠ selected → Measurable (fun x => D x j))
    (C : ℝ) (hbound : ∀ j, j ≠ selected → OriginalMarginalBound μ E (fun x => D x j) C) :
    (∫ x in E, data.majorant length (D x) ∂μ) ≤
      max 1 C * data.constant * ((q : ℝ) ^ length) ^ (-data.saving) := by
  let D' (x : Ω) (j : Fin s) := Fin.cast (windowPowerSplit q length) (D x j)
  have hD' (j : Fin s) (hj : j ≠ selected) : Measurable (fun x => D' x j) :=
    (measurable_of_finite (Fin.cast (windowPowerSplit q length))).comp (hD j hj)
  have hb (j : Fin s) (hj : j ≠ selected) :
      OriginalMarginalBound μ E (fun x => D' x j) (max 1 C) :=
    originalMarginalBound_finCast μ E (windowPowerSplit q length) (fun x => D x j) _
      (originalMarginalBound_mono_constant μ E (fun x => D x j) (le_max_right 1 C) (hbound j hj))
  exact integral_halfWindow_original_majorant μ E hq data.scales.blockLength_pos
    length selected data.scales.badSet D' hD' (max 1 C) (le_max_left 1 C) hb
    data.gap data.gap_pos.le data.gap_cap data.scales.badSet_fraction
    data.resetSaving data.resetConstant data.resetConstant_pos.le

/-- Paper: b:finite-window. The constructed majorant is integrable
using only the original measurable single-offset residues. -/
theorem integrable_majorant {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (length : ℕ)
    (D : Ω → Fin s → Fin (q ^ length))
    (hD : ∀ j, j ≠ selected → Measurable (fun x => D x j)) :
    Integrable (fun x => data.majorant length (D x)) μ := by
  apply (integrable_const _).add
  apply integrable_automataOffsetMomentMajorant
  intro j hj
  exact (measurable_of_finite (upperOffset (hq := hq) length)).comp (hD j hj)

/-- Paper: b:finite-window. The complete finite-state Haar window
estimate follows from the actual finite construction and the unchanged
original offset marginals. There is no reset-conditioned probability. -/
theorem integral_correlation_bound
    {Group Ω : Type*} [AddCommGroup Group] [MeasurableSpace Group]
    [MeasurableAdd Group] [MeasurableAdd₂ Group] [MeasurableSpace Ω]
    (measure : Measure Group) [IsProbabilityMeasure measure] [IsAddLeftInvariant measure]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Set Ω)
    (centered : Fin s → Bool) (hcentered : centered selected = true)
    (parity : Fin s → ℕ) (incoming outgoing : ∀ j, Automaton.ImageState (S := S j))
    (history : ∀ j, ∃ word, (M j).image Finset.univ word = (incoming j).val.1)
    (length : ℕ) (embedding : Group →+ UnitAddCircle) (hmeasurable : Measurable embedding)
    (offset : Ω → Fin s → ℝ) (hoffset : ∀ x, offset x selected = 0)
    (shift : Fin (q ^ length) → Group)
    (hshift : ∀ u, embedding (shift u) =
      (((u.val : ℝ) / (q ^ length : ℕ) : ℝ) : UnitAddCircle))
    (hD : ∀ j, j ≠ selected → Measurable (fun x =>
      windowOffsetResidues (pow_pos (by omega : 0 < q) length) (offset x) j))
    (C : ℝ) (hbound : ∀ j, j ≠ selected → OriginalMarginalBound μ E
      (fun x => windowOffsetResidues (pow_pos (by omega : 0 < q) length) (offset x) j) C) :
    (∫ x in E, functionWindowCorrelation measure
      (haarCellProduct embedding (q ^ length)
        (fun j => (frames j).windowEntryTable hq (centered j) (parity j)
          (incoming j) (outgoing j) length) (offset x)) n ∂μ) ≤
      max 1 C * data.constant * ((q : ℝ) ^ length) ^ (-data.saving) := by
  let D (x : Ω) := windowOffsetResidues (pow_pos (by omega : 0 < q) length) (offset x)
  apply le_trans _ (data.integral_majorant_bound μ E length D hD C hbound)
  apply integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun x => functionWindowCorrelation_nonneg _ _ _)
    (data.integrable_majorant (μ.restrict E) length D hD)
  exact Filter.Eventually.of_forall fun x => data.correlation_le_majorant measure
    centered hcentered parity incoming outgoing history length embedding hmeasurable
    (offset x) (hoffset x) shift hshift

end WindowContractionData
end
end GelfondSarnak.Automata
