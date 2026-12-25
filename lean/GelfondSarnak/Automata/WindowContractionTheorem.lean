import GelfondSarnak.Automata.WindowContraction
import GelfondSarnak.Carry.HaarModels

/-!
# The finite-state centered window theorem

The saving and constant precede every window length, entry, probability
space, event and Haar model. The only probabilistic input is the original
single-offset event marginal. The circle and normalized finite grid are
concrete instances of the same constructed bound.
-/

set_option autoImplicit false

universe u v

namespace GelfondSarnak.Automata

noncomputable section
open Classical MeasureTheory MeasureTheory.Measure

variable {q s : ℕ} {S : Fin s → Type*}
  [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
  {M : ∀ j, Automaton q (S j)} (frames : ∀ j, ResetFrame (M j))

/-- Paper: b:finite-window. Every finite family of actual automata has a positive uniform
centered-window power saving. The constants precede all lengths, entering and exiting tracked pairs,
conjugations, original offset laws, events and probability Haar models. There is no GRH,
window-transfer or contraction assumption. Taking `n = a - 1` gives exactly the paper's correlation
for every `a ≥ 2`. The theorem also retains the valid case `n = 0`. -/
theorem finite_state_window_contraction (hq : 2 ≤ q) (selected : Fin s) (n : ℕ) :
    ∃ saving constant : ℝ, 0 < saving ∧ 0 < constant ∧
      ∀ (Group : Type u) [AddCommGroup Group] [MeasurableSpace Group]
        [MeasurableAdd Group] [MeasurableAdd₂ Group]
        (Ω : Type v) [MeasurableSpace Ω]
        (measure : Measure Group) [IsProbabilityMeasure measure] [IsAddLeftInvariant measure]
        (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Set Ω)
        (centered : Fin s → Bool), centered selected = true →
        ∀ (parity : Fin s → ℕ) (incoming outgoing : ∀ j, Automaton.ImageState (S := S j)),
        (∀ j, ∃ word, (M j).image Finset.univ word = (incoming j).val.1) →
        ∀ (length : ℕ) (embedding : Group →+ UnitAddCircle), Measurable embedding →
        ∀ (offset : Ω → Fin s → ℝ), (∀ x, offset x selected = 0) →
        ∀ (shift : Fin (q ^ length) → Group),
        (∀ u, embedding (shift u) =
          (((u.val : ℝ) / (q ^ length : ℕ) : ℝ) : UnitAddCircle)) →
        (∀ j, j ≠ selected → Measurable (fun x =>
          windowOffsetResidues (pow_pos (by omega : 0 < q) length) (offset x) j)) →
        ∀ (C : ℝ), (∀ j, j ≠ selected → OriginalMarginalBound μ E
          (fun x => windowOffsetResidues (pow_pos (by omega : 0 < q) length) (offset x) j) C) →
        (∫ x in E, functionWindowCorrelation measure
          (haarCellProduct embedding (q ^ length)
            (fun j => (frames j).windowEntryTable hq (centered j) (parity j)
              (incoming j) (outgoing j) length) (offset x)) n ∂μ) ≤
          max 1 C * constant * ((q : ℝ) ^ length) ^ (-saving) := by
  obtain ⟨data⟩ := exists_windowContractionData frames hq selected n
  refine ⟨data.saving, data.constant, data.saving_pos, data.constant_pos, ?_⟩
  intro Group _ _ _ _ Ω _ measure _ _ μ _ E centered hcentered parity incoming outgoing
    history length embedding hmeasurable offset hoffset shift hshift hD C hbound
  exact data.integral_correlation_bound measure μ E centered hcentered parity incoming outgoing
    history length embedding hmeasurable offset hoffset shift hshift hD C hbound

namespace WindowContractionData

variable {frames} {hq : 2 ≤ q} {selected : Fin s} {n : ℕ}
  (data : WindowContractionData frames hq selected n)

/-- Paper: b:finite-window. On the actual unit circle the finite
construction gives the normalized Haar window estimate with the same
constants and the literal original offset law. -/
theorem integral_circle_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Set Ω)
    (centered : Fin s → Bool) (hcentered : centered selected = true)
    (parity : Fin s → ℕ) (incoming outgoing : ∀ j, Automaton.ImageState (S := S j))
    (history : ∀ j, ∃ word, (M j).image Finset.univ word = (incoming j).val.1)
    (length : ℕ) (offset : Ω → Fin s → ℝ) (hoffset : ∀ x, offset x selected = 0)
    (hD : ∀ j, j ≠ selected → Measurable (fun x =>
      windowOffsetResidues (pow_pos (by omega : 0 < q) length) (offset x) j))
    (C : ℝ) (hbound : ∀ j, j ≠ selected → OriginalMarginalBound μ E
      (fun x => windowOffsetResidues (pow_pos (by omega : 0 < q) length) (offset x) j) C) :
    (∫ x in E, functionWindowCorrelation (volume : Measure UnitAddCircle)
      (haarCellProduct (AddMonoidHom.id UnitAddCircle) (q ^ length)
        (fun j => (frames j).windowEntryTable hq (centered j) (parity j)
          (incoming j) (outgoing j) length) (offset x)) n ∂μ) ≤
      max 1 C * data.constant * ((q : ℝ) ^ length) ^ (-data.saving) := by
  letI : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  exact data.integral_correlation_bound volume μ E centered hcentered parity incoming outgoing
    history length (AddMonoidHom.id UnitAddCircle) measurable_id offset hoffset
    (fun u => (((u.val : ℝ) / (q ^ length : ℕ) : ℝ) : UnitAddCircle))
    (fun _ => rfl) hD C hbound

local instance gridMeasurableAdd (Q : ℕ) [NeZero Q] : MeasurableAdd (ZMod Q) where
  measurable_const_add _ := measurable_of_countable _
  measurable_add_const _ := measurable_of_countable _

local instance gridMeasurableAdd₂ (Q : ℕ) [NeZero Q] : MeasurableAdd₂ (ZMod Q) where
  measurable_add := measurable_of_countable _

/-- Paper: b:finite-window. On the actual finite grid with
normalized counting measure the same finite construction gives the
same constants, retaining every original residue and event. -/
theorem integral_grid_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Set Ω)
    (centered : Fin s → Bool) (hcentered : centered selected = true)
    (parity : Fin s → ℕ) (incoming outgoing : ∀ j, Automaton.ImageState (S := S j))
    (history : ∀ j, ∃ word, (M j).image Finset.univ word = (incoming j).val.1)
    (length : ℕ) [NeZero (q ^ length)]
    (offset : Ω → Fin s → ℝ) (hoffset : ∀ x, offset x selected = 0)
    (hD : ∀ j, j ≠ selected → Measurable (fun x =>
      windowOffsetResidues (pow_pos (by omega : 0 < q) length) (offset x) j))
    (C : ℝ) (hbound : ∀ j, j ≠ selected → OriginalMarginalBound μ E
      (fun x => windowOffsetResidues (pow_pos (by omega : 0 < q) length) (offset x) j) C) :
    (∫ x in E, functionWindowCorrelation (gridHaarMeasure (q ^ length))
      (haarCellProduct ZMod.toAddCircle (q ^ length)
        (fun j => (frames j).windowEntryTable hq (centered j) (parity j)
          (incoming j) (outgoing j) length) (offset x)) n ∂μ) ≤
      max 1 C * data.constant * ((q : ℝ) ^ length) ^ (-data.saving) := by
  exact data.integral_correlation_bound (gridHaarMeasure (q ^ length)) μ E centered hcentered
    parity incoming outgoing history length ZMod.toAddCircle (measurable_of_countable _)
    offset hoffset (fun u => (u.val : ZMod (q ^ length)))
    (fun u => ZMod.toAddCircle_natCast u.val) hD C hbound

end WindowContractionData
end
end GelfondSarnak.Automata
