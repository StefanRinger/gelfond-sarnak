module

public import GelfondSarnak.Carry.HaarBound

@[expose] public section

/-! # Measurability and integrability of the actual random window correlation -/

noncomputable section

namespace GelfondSarnak

open Classical MeasureTheory MeasureTheory.Measure
open scoped BigOperators

/-- Paper: `b:lem-randomoffsets`, jointly measurable offsets and coordinates give a measurable cube
phase. -/
theorem measurable_e_haarCubePhase_variable_offsets {Ω G : Type*} [MeasurableSpace Ω]
    [AddCommGroup G] [MeasurableSpace G] {a s : ℕ}
    (ι : G →+ UnitAddCircle) (hι : Measurable ι)
    (q Q : ℕ) (w : Fin s → ℕ → ℝ) (c : Ω → Fin s → ℝ)
    (hc : ∀ j, Measurable (fun p => c p j))
    (x₀ : Ω → G) (x : Ω → Fin a → G) (hx₀ : Measurable x₀)
    (hx : ∀ i, Measurable (fun p => x p i)) :
    Measurable (fun p => e (haarCubePhase ι q Q w (c p) (x₀ p) (x p))) := by
  apply (continuous_subtype_val.comp Real.continuous_fourierChar).measurable.comp
  have hbase := (measurable_circleRepresentative.comp hι).comp hx₀
  have hinc (i : Fin a) := (measurable_circleRepresentative.comp hι).comp (hx i)
  unfold haarCubePhase realCubePhase cubeSignedSum
  apply Finset.measurable_sum
  intro j _
  apply Finset.measurable_sum
  intro ω _
  apply Measurable.const_mul
  exact (measurable_of_countable (weightedDigitSum q (w j))).comp
    ((measurable_windowReadout Q).comp
      ((hbase.add (Finset.measurable_sum _ fun i _ => hinc i)).add (hc j)))

/-- Paper: `b:lem-randomoffsets`, the actual random correlation is measurable. -/
theorem measurable_haarWindowCorrelation {Ω G : Type*} [MeasurableSpace Ω]
    [AddCommGroup G] [MeasurableSpace G] {n s : ℕ}
    (ν : Measure G) [IsProbabilityMeasure ν]
    (ι : G →+ UnitAddCircle) (hι : Measurable ι)
    (q Q : ℕ) (w : Fin s → ℕ → ℝ) (c : Ω → Fin s → ℝ)
    (hc : ∀ j, Measurable (fun x => c x j)) :
    Measurable (fun x => haarWindowCorrelation ν ι q Q w (c x) n) := by
  have hphase : Measurable (fun p : (Ω × (Fin n → G)) × G =>
      e (haarCubePhase ι q Q w (c p.1.1) p.2 p.1.2)) :=
    measurable_e_haarCubePhase_variable_offsets (Ω := (Ω × (Fin n → G)) × G) (a := n) ι hι q Q w
      (fun p => c p.1.1) (fun j => (hc j).comp (measurable_fst.comp measurable_fst))
      (fun p => p.2) (fun p => p.1.2) measurable_snd
      (fun i => (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))
  unfold haarWindowCorrelation
  exact hphase.stronglyMeasurable.integral_prod_right'.norm.integral_prod_right.measurable

/-- Paper: `b:lem-randomoffsets`, every norm-averaged window correlation is at most one. -/
theorem haarWindowCorrelation_le_one {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    {s : ℕ} (ν : Measure G) [IsProbabilityMeasure ν]
    (ι : G →+ UnitAddCircle) (q Q : ℕ) (w : Fin s → ℕ → ℝ)
    (c : Fin s → ℝ) (n : ℕ) : haarWindowCorrelation ν ι q Q w c n ≤ 1 := by
  have hnorm (z : Fin n → G) : ‖∫ x, e (haarCubePhase ι q Q w c x z) ∂ν‖ ≤ (1 : ℝ) := by
    simpa using norm_integral_le_of_norm_le_const (μ := ν)
      (Filter.Eventually.of_forall fun x => (norm_e (haarCubePhase ι q Q w c x z)).le)
  have h := integral_mono_of_nonneg
    (μ := Measure.pi fun _ : Fin n => ν)
    (Filter.Eventually.of_forall fun z => norm_nonneg (∫ x, e (haarCubePhase ι q Q w c x z) ∂ν))
    (integrable_const (1 : ℝ)) (Filter.Eventually.of_forall hnorm)
  simpa only [haarWindowCorrelation, integral_const, probReal_univ, one_smul] using h

/-- Paper: `b:lem-randomoffsets`, the expectation is an ordinary integrable Bochner expectation. -/
theorem integrable_haarWindowCorrelation {Ω G : Type*} [MeasurableSpace Ω]
    [AddCommGroup G] [MeasurableSpace G] {n s : ℕ}
    (μ : Measure Ω) [IsFiniteMeasure μ] (ν : Measure G) [IsProbabilityMeasure ν]
    (ι : G →+ UnitAddCircle) (hι : Measurable ι)
    (q Q : ℕ) (w : Fin s → ℕ → ℝ) (c : Ω → Fin s → ℝ)
    (hc : ∀ j, Measurable (fun x => c x j)) :
    Integrable (fun x => haarWindowCorrelation ν ι q Q w (c x) n) μ := by
  apply Integrable.of_bound (measurable_haarWindowCorrelation ν ι hι q Q w c hc).aestronglyMeasurable 1
  apply Filter.Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (haarWindowCorrelation_nonneg ν ι q Q w (c x) n)]
  exact haarWindowCorrelation_le_one ν ι q Q w (c x) n

end GelfondSarnak
