import GelfondSarnak.Morphic.Empirical

/-!
# Elementary facts about joint empirical limits

Marginals of joint limits, measurability of the step maps, invariance of the
marginals from invariance of the joint limit, and the intertwining relations
between the Koopman operators and the pullbacks to the joint system.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace BoundedContinuousFunction

variable {P : MorphicPresentation}

/-- The weight marginal of a joint empirical limit is an ordinary empirical limit
of the shifted weights on the same windows. -/
theorem IsJointLimit.weightLimit {d : EmpiricalData P} {ξ : Measure P.JointPoint}
    (h : IsJointLimit d ξ) : IsWeightLimit d.lo d.hi d.weight (ξ.map Prod.snd) := by
  haveI := h.1
  refine ⟨inferInstance, fun φ => ?_⟩
  have h' := h.2 (φ.compContinuous ⟨Prod.snd, continuous_snd⟩)
  rw [integral_map measurable_snd.aemeasurable φ.continuous.aestronglyMeasurable]
  simpa [EmpiricalData.average, EmpiricalData.window] using h'

namespace MorphicPresentation

variable (P)

theorem continuous_sysStep (D : ℕ) : Continuous (P.sysStep D) :=
  ((P.continuous_orbitShift.iterate D).comp continuous_fst).prodMk continuous_snd

theorem continuous_jointStep (D : ℕ) : Continuous (P.jointStep D) :=
  ((P.continuous_sysStep D).comp continuous_fst).prodMk (continuous_shift2.comp continuous_snd)

theorem measurable_sysStep (D : ℕ) : Measurable (P.sysStep D) :=
  (P.continuous_sysStep D).measurable

theorem measurable_jointStep (D : ℕ) : Measurable (P.jointStep D) :=
  (P.continuous_jointStep D).measurable

end MorphicPresentation

/-- Invariance of the system marginal from invariance of the joint limit. -/
theorem measurePreserving_sysStep_of_joint {D : ℕ} {ξ : Measure P.JointPoint}
    (hJ : MeasurePreserving (P.jointStep D) ξ ξ) :
    MeasurePreserving (P.sysStep D) (ξ.map Prod.fst) (ξ.map Prod.fst) := by
  refine ⟨P.measurable_sysStep D, ?_⟩
  rw [Measure.map_map (P.measurable_sysStep D) measurable_fst]
  have h : P.sysStep D ∘ Prod.fst = Prod.fst ∘ P.jointStep D := rfl
  rw [h, ← Measure.map_map measurable_fst (P.measurable_jointStep D), hJ.map_eq]

/-- Invariance of the weight marginal from invariance of the joint limit. -/
theorem measurePreserving_shift2_of_joint {D : ℕ} {ξ : Measure P.JointPoint}
    (hJ : MeasurePreserving (P.jointStep D) ξ ξ) :
    MeasurePreserving shift2 (ξ.map Prod.snd) (ξ.map Prod.snd) := by
  refine ⟨measurable_shift2, ?_⟩
  rw [Measure.map_map measurable_shift2 measurable_snd]
  have h : shift2 ∘ Prod.snd = Prod.snd ∘ P.jointStep D := rfl
  rw [h, ← Measure.map_map measurable_snd (P.measurable_jointStep D), hJ.map_eq]

/-- The pullback of system observables intertwines `T^D` with `T^D × S`. -/
theorem pullFst_koopman {D : ℕ} {ξ : Measure P.JointPoint}
    (hR : MeasurePreserving (P.sysStep D) (ξ.map Prod.fst) (ξ.map Prod.fst))
    (hJ : MeasurePreserving (P.jointStep D) ξ ξ) (F : Lp ℂ 2 (ξ.map Prod.fst)) :
    pullFst ξ (koopman hR F) = koopman hJ (pullFst ξ F) := by
  change Lp.compMeasurePreserving Prod.fst (measurePreserving_fst_map ξ)
      (Lp.compMeasurePreserving (P.sysStep D) hR F) =
    Lp.compMeasurePreserving (P.jointStep D) hJ
      (Lp.compMeasurePreserving Prod.fst (measurePreserving_fst_map ξ) F)
  rw [← Lp.compMeasurePreserving_comp_apply, ← Lp.compMeasurePreserving_comp_apply]
  rfl

/-- The pullback of weight observables intertwines `S` with `T^D × S`. -/
theorem pullSnd_koopman {D : ℕ} {ξ : Measure P.JointPoint}
    (hS : MeasurePreserving shift2 (ξ.map Prod.snd) (ξ.map Prod.snd))
    (hJ : MeasurePreserving (P.jointStep D) ξ ξ) (G : Lp ℂ 2 (ξ.map Prod.snd)) :
    pullSnd ξ (koopman hS G) = koopman hJ (pullSnd ξ G) := by
  change Lp.compMeasurePreserving Prod.snd (measurePreserving_snd_map ξ)
      (Lp.compMeasurePreserving shift2 hS G) =
    Lp.compMeasurePreserving (P.jointStep D) hJ
      (Lp.compMeasurePreserving Prod.snd (measurePreserving_snd_map ξ) G)
  rw [← Lp.compMeasurePreserving_comp_apply, ← Lp.compMeasurePreserving_comp_apply]
  rfl

end

end GelfondSarnak.Morphic
