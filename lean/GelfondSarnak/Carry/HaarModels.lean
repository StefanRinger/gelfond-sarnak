module

public import GelfondSarnak.Carry.RandomOffsets
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section

/-!
# The circle and the finite grid

These are the two concrete probability Haar models in the paper.
The grid is represented by `ZMod Q` with normalized counting measure;
its additive embedding sends a residue `u` to `u / Q` modulo one.
-/

noncomputable section

namespace GelfondSarnak

open Classical MeasureTheory MeasureTheory.Measure
open scoped BigOperators ENNReal

local instance gridMeasurableAdd (Q : ℕ) [NeZero Q] : MeasurableAdd (ZMod Q) where
  measurable_const_add _ := measurable_of_countable _
  measurable_add_const _ := measurable_of_countable _

/-- Paper: `b:lem-randomoffsets`, normalized counting measure on the grid `Q⁻¹ℤ/ℤ`. -/
def gridHaarMeasure (Q : ℕ) [NeZero Q] : Measure (ZMod Q) :=
  ((Measure.count : Measure (ZMod Q)) Set.univ)⁻¹ • Measure.count

instance gridHaarMeasure_probability (Q : ℕ) [NeZero Q] :
    IsProbabilityMeasure (gridHaarMeasure Q) := by
  unfold gridHaarMeasure
  infer_instance

instance gridHaarMeasure_addLeftInvariant (Q : ℕ) [NeZero Q] :
    IsAddLeftInvariant (gridHaarMeasure Q) := by
  unfold gridHaarMeasure
  infer_instance

/-- Paper: `b:lem-randomoffsets`, grid Haar integrals are exactly normalized finite averages. -/
theorem integral_gridHaarMeasure (Q : ℕ) [NeZero Q] (f : ZMod Q → ℂ) :
    (∫ x, f x ∂gridHaarMeasure Q) = (Q : ℂ)⁻¹ * ∑ x : ZMod Q, f x := by
  have hc : (Measure.count : Measure (ZMod Q)) Set.univ = (Q : ℝ≥0∞) := by
    rw [Measure.count_apply_finite Set.univ Set.finite_univ]
    simp
  rw [gridHaarMeasure, integral_smul_measure, integral_count, hc]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_natCast]

/-- Paper: `randombound`, the complete random-offset power saving on the circle. -/
theorem randomOffsetPowerSaving_circle {Ω : Type*} [MeasurableSpace Ω]
    {n s q Q : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Set Ω)
    (hq : 2 ≤ q) (hQ : 0 < Q) (k : ℕ) (hQ₀Q : q ^ k ∣ Q)
    (w : Fin s → ℕ → ℝ) (hw : ∀ j, w j 0 = 0) (j₀ : Fin s)
    (hactive : 0 < carryDefect q (w j₀))
    (c : Ω → Fin s → ℝ) (hc : ∀ j, Measurable (fun x => c x j))
    (hc₀ : ∀ x, c x j₀ = 0) (C : ℝ) (hC : 1 ≤ C)
    (hbound : ∀ j, j ≠ j₀ → OriginalMarginalBound μ E
      (fun x => windowResiduesModulo (pow_pos (by omega : 0 < q) k) Q (c x) j) C) :
    0 < carrySavingExponent (n + 1) s q (w j₀) ∧
      (∫ x in E, haarWindowCorrelation (volume : Measure UnitAddCircle)
        (AddMonoidHom.id UnitAddCircle) q Q w (c x) n ∂μ) ≤
        C * Real.exp (3 * carryRate (n + 1) s q (w j₀) / 8) *
          ((q : ℝ) ^ k) ^ (-carrySavingExponent (n + 1) s q (w j₀)) := by
  letI : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  exact randomOffsetPowerSaving μ E volume hq hQ k hQ₀Q
    (AddMonoidHom.id UnitAddCircle) measurable_id
    (fun u : Fin Q => (((u.val : ℝ) / Q : ℝ) : UnitAddCircle))
    (fun _ => rfl) w hw j₀ hactive c hc hc₀ C hC hbound

/-- Paper: `randombound`, the complete random-offset power saving on the finite grid. -/
theorem randomOffsetPowerSaving_grid {Ω : Type*} [MeasurableSpace Ω]
    {n s q Q : ℕ} [NeZero Q]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Set Ω)
    (hq : 2 ≤ q) (k : ℕ) (hQ₀Q : q ^ k ∣ Q)
    (w : Fin s → ℕ → ℝ) (hw : ∀ j, w j 0 = 0) (j₀ : Fin s)
    (hactive : 0 < carryDefect q (w j₀))
    (c : Ω → Fin s → ℝ) (hc : ∀ j, Measurable (fun x => c x j))
    (hc₀ : ∀ x, c x j₀ = 0) (C : ℝ) (hC : 1 ≤ C)
    (hbound : ∀ j, j ≠ j₀ → OriginalMarginalBound μ E
      (fun x => windowResiduesModulo (pow_pos (by omega : 0 < q) k) Q (c x) j) C) :
    0 < carrySavingExponent (n + 1) s q (w j₀) ∧
      (∫ x in E, haarWindowCorrelation (gridHaarMeasure Q)
        ZMod.toAddCircle q Q w (c x) n ∂μ) ≤
        C * Real.exp (3 * carryRate (n + 1) s q (w j₀) / 8) *
          ((q : ℝ) ^ k) ^ (-carrySavingExponent (n + 1) s q (w j₀)) := by
  exact randomOffsetPowerSaving μ E (gridHaarMeasure Q) hq (NeZero.pos Q) k hQ₀Q
    ZMod.toAddCircle (measurable_of_countable _) (fun u : Fin Q => (u.val : ZMod Q))
    (fun u => ZMod.toAddCircle_natCast u.val) w hw j₀ hactive c hc hc₀ C hC hbound

end GelfondSarnak
