import GelfondSarnak.MorphicSystems.UniqueErgodicModels.PointFromModel
import GelfondSarnak.MorphicSystems.UniqueErgodicModels.ModelsFromPoint
import GelfondSarnak.MorphicSystems.UniqueErgodicModels.UniformConvergence
import GelfondSarnak.MorphicSystems.UniqueErgodicModels.BlockToStrongMOMO
import GelfondSarnak.MorphicSystems.UniqueErgodicModels.SubstitutionEmbedding
import GelfondSarnak.MorphicSystems.TwoSidedMain

/-!
# Uniquely ergodic models of substitution systems (`cor:momo-models`)

`uniquelyErgodicModels_holds` proves `cor:momo-models` without hypotheses. The steps are

* `strongMOMO_twoSided`, `strongMOMO_substitution`: the two-sided subshift of a morphic word and
  the subshift `X_θ` of an arbitrary substitution have the strong MOMO property relative to `μ`,
  `λ` and every bounded multiplicative function with vanishing fixed-lag two-point correlations
  (from `d:block` and `d:mobius`);
* `modelConclusions_of_strongMOMO`: a compact metrizable system with the strong MOMO property
  relative to a bounded `u` satisfies P1, P2 and P3 for each of its invariant probability
  measures, and the weighted averages converge uniformly in every uniquely ergodic model.
-/

set_option autoImplicit false

namespace GelfondSarnak.UniqueErgodicModels

open Filter Topology MeasureTheory TopologicalSpace GelfondSarnak.Morphic GelfondSarnak.MorphicSystems

universe v

/-- The Main Theorem of arXiv:1704.03506 in the direction used here, together with uniform
convergence: if a topological system `(X, T)` has the strong MOMO property relative to a bounded
`u`, then for every invariant probability measure `ν` the system `(X, ν, T)` has the properties
P1, P2 and P3 relative to `u`, and `sup_y |N⁻¹ ∑_{n < N} g(S^n y) u(n)| → 0` in each of its uniquely
ergodic models `(Y, S)`. -/
theorem modelConclusions_of_strongMOMO {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T)
    {u : ℕ → ℂ} (hu : ∃ C : ℝ, ∀ n, ‖u n‖ ≤ C) (hS : StrongMOMO T u) (ν : Measure X)
    [IsProbabilityMeasure ν] (hν : MeasurePreserving T ν ν) : ModelConclusions.{v} ν T u := by
  have hP1 : PropertyP1.{0} ν T u :=
    ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, T, ν, hT, hS,
      inferInstance, hν, MeasurablyIsomorphic.refl ν T⟩
  have hP2 : PropertyP2.{v} ν T u := propertyP2_of_propertyP1 hu hP1
  have hP3 : PropertyP3.{v} ν T u := propertyP3_of_propertyP2 hP2
  exact ⟨hP1, hP2, hP3, fun Y _ _ _ _ _ S νY hSc hue hiso g =>
    (hP3 Y S νY hSc hue hiso).tendsto_iSup hu g⟩

/-- The weights of `cor:momo-models` satisfy the hypotheses of `d:block`; for `μ` and `λ` this is
`d:mobius`. -/
theorem AdmissibleWeight.hypotheses {u : ℕ → ℂ} (hu : AdmissibleWeight u) :
    BoundedSeq u ∧ CoprimeMultiplicative u ∧ TwoPointCondition fun _ => u := by
  rcases hu with rfl | rfl | hu
  · exact ⟨⟨1, mobius_hyps.1 0⟩, mobius_hyps.2.1 0, mobius_hyps.2.2⟩
  · exact ⟨⟨1, liouville_hyps.1 0⟩, liouville_hyps.2.1 0, liouville_hyps.2.2⟩
  · exact hu

/-- The two-sided subshift of every morphic word has the strong MOMO property relative to the
admissible weights. -/
theorem strongMOMO_twoSided {u : ℕ → ℂ} (hu : AdmissibleWeight u) (P : MorphicPresentation) :
    StrongMOMO (twoShift P 1) u := by
  obtain ⟨⟨C, hC⟩, hmult, htwo⟩ := hu.hypotheses
  refine strongMOMO_of_block ⟨C, hC⟩ fun f => factorBlock_twoShift ?_
  exact ((blockConclusion_holds P 1 le_rfl (fun _ => u) C (fun _ => hC) (fun _ => hmult)
    htwo).2.2.1 f).1

/-- The two-sided subshift `X_θ` of every substitution has the strong MOMO property relative to
the admissible weights. -/
theorem strongMOMO_substitution {u : ℕ → ℂ} (hu : AdmissibleWeight u) {A : Type} [Finite A]
    [TopologicalSpace A] [DiscreteTopology A] (θ : A → List A) :
    StrongMOMO (substitutionShift θ) u := by
  intro b hb0 hb hgap x f
  obtain ⟨P, j, hj, hjT⟩ := exists_embedding_twoSided θ ⟨x 0⟩
  exact (strongMOMO_twoSided hu P).of_isClosedEmbedding hj hjT b hb0 hb hgap x f

theorem continuous_twoShift_one (P : MorphicPresentation) : Continuous (twoShift P 1) := by
  refine Continuous.subtype_mk (continuous_pi fun n => ?_) _
  exact (continuous_apply (n + 1)).comp continuous_subtype_val

/-- `cor:momo-models` ("Uniquely ergodic models"), without hypotheses: for the two-sided subshift
`X` of a morphic word or of an arbitrary substitution, every ergodic shift-invariant Borel
probability measure `ν` on `X`, and `u = μ`, `u = λ` or `u` bounded multiplicative with vanishing
fixed-lag two-point correlations, `(X, B(X), ν, S)` has the properties P1, P2 and P3 relative to
`u`, and `sup_{y ∈ Y} |N⁻¹ ∑_{n < N} g(T_Y^n y) u(n)| → 0` for every uniquely ergodic model
`(Y, T_Y)` and every `g ∈ C(Y)`. -/
theorem uniquelyErgodicModels_holds : UniquelyErgodicModelsStatement.{v} := by
  intro u hu
  have hbdd : ∃ C : ℝ, ∀ n, ‖u n‖ ≤ C := hu.hypotheses.1
  refine ⟨fun P ν hν herg => ?_, fun A _ _ _ _ _ θ ν hν herg => ?_⟩
  · exact modelConclusions_of_strongMOMO (continuous_twoShift_one P) hbdd
      (strongMOMO_twoSided hu P) ν herg.toMeasurePreserving
  · exact modelConclusions_of_strongMOMO (continuous_substitutionShift θ) hbdd
      (strongMOMO_substitution hu θ) ν herg.toMeasurePreserving

end GelfondSarnak.UniqueErgodicModels
