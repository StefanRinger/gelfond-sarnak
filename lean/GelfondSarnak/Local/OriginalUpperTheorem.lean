module

public import GelfondSarnak.Local.OriginalUpperErrorBudget
public import GelfondSarnak.Local.OriginalModelAffine

@[expose] public section

/-! # The complete nonlinear upper iteration from only the original local tests -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators
namespace GelfondSarnak.Local
open Parameters Targets Probability Filter

/-- Paper: b:sp-iteration. One threshold chosen before all frequencies and original data makes every
actual nonlinear upper stage regular. The affine forms, copied inputs, margins, future intervals,
factor counts and original grid comparisons are all proved from the original root tests. -/
theorem eventually_originalUpperModel_regular {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (weights : LocalWeights shape) (datum : LocalDatum shape), LocalRootTests grid datum →
      ∀ (v : OriginalTreeSample fixed N) (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
        (n : ℕ), n < leafCount fixed →
      ∀ (d : History.{0,0} (originalUpperModel fixed hs grid weights datum (originalSampleInput fixed N v) hQ).DrawPool n)
        (u : History.{0,0} (originalUpperModel fixed hs grid weights datum (originalSampleInput fixed N v) hQ).UniformPool n),
      (originalUpperModel fixed hs grid weights datum (originalSampleInput fixed N v) hQ).StageRegular n d u := by
  filter_upwards [eventually_originalUpperModel_regular_of_affine fixed hs,
    eventually_originalUpperModel_affine fixed hs] with N hreg haff
  intro grid weights datum hroot v hQ n hn d u
  apply hreg grid weights datum (originalSampleInput fixed N v) hQ n hn d u
  intro pair hp z
  have hh := haff grid weights datum hroot v hQ n hn d u pair hp z
  have hlength : (originalUpperModel fixed hs grid weights datum (originalSampleInput fixed N v) hQ).length
      ((originalUpperModel fixed hs grid weights datum (originalSampleInput fixed N v) hQ).current n) =
        actualUpperLeafLength fixed N n := by
    change originalUpperPoolLength fixed N (originalUpperCurrent fixed n) = _
    rw [originalUpperCurrent_eq fixed n hn]
    rfl
  rw [hlength] at hh
  exact hh

/-- Paper: b:sp-iteration. The complete actual nonlinear upper iteration follows from the
literal original root tests alone, at the explicit original epsilon and with one fixed
frequency-independent error coefficient. -/
theorem eventually_original_upper_iteration {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (weights : LocalWeights shape) (datum : LocalDatum shape), LocalRootTests grid datum →
      ∀ (v : OriginalTreeSample fixed N) (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N),
      let model := originalUpperModel fixed hs grid weights datum (originalSampleInput fixed N v) hQ
      model.value.{0,0,0} 0 (PUnit.unit, PUnit.unit) ^
          (2 ^ upperDirectionTotal (originalUpperDirections fixed) (leafCount fixed)) ≤
        (causalJointLaw.{0,0,0,0} model.uniforms model.kernel (leafCount fixed)).real (model.value (leafCount fixed)) +
          originalUpperTotalError fixed / localRadix fixed (localEpsilon fixed) N := by
  filter_upwards [eventually_originalUpperModel_regular fixed hs, eventually_local_height_cap fixed] with N hreg hcap
  intro grid weights datum hroot v hQ
  exact originalUpperModel_iteration fixed hs grid weights datum (originalSampleInput fixed N v) hQ
    (fun a => (hcap grid a).2) (fun n hn d u => hreg grid weights datum hroot v hQ n hn d u)

end GelfondSarnak.Local
