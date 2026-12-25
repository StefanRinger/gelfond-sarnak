import GelfondSarnak.ProofInputs
import GelfondSarnak.Targets.MainFromGlobal
import GelfondSarnak.Local.LocalWindowTheorem

/-! The local window theorem, and the main word theorem from the digital estimate. The two theorems on
the digital estimate below only specialize the statements `ProofInputs.GlobalDigitalEstimate` and
`ProofInputs.UniformPolynomialDigitalEstimate`, which are proved in
`Power/PowerGlobalConclusion.lean` and `Transfer/PolynomialGlobalConclusion.lean`; the
theorems without hypotheses are in `MainTheorems/Main.lean`. -/

set_option autoImplicit false

namespace GelfondSarnak

/-- Paper: master:B.
The joint word theorem is proved from the fixed-input global estimate B,
including prime starts and the omitted finite initial interval. The global
estimate is a hypothesis here; it is proved in `Power/PowerGlobalConclusion.lean`. -/
theorem mainTheorem (digitalEstimate : ProofInputs.GlobalDigitalEstimate)
    (data : Targets.MainData) : Targets.MainConclusion data :=
  Targets.mainConclusion_of_global data (digitalEstimate (Targets.mainGlobalData data) data.input)

/-- Paper: b:digital-estimate, global:uniform. Specialization of `ProofInputs.GlobalDigitalEstimate`
to one input. -/
theorem digitalEstimateTheorem (digitalEstimate : ProofInputs.GlobalDigitalEstimate)
    (data : Targets.GlobalData) (input : Targets.AdmissibleInput) :
    Targets.GlobalConclusion data input :=
  digitalEstimate data input

/-- Paper: b:digital-estimate, b:glob-coefficient-uniformity. The coefficient-uniform form
of `digitalEstimateTheorem`, a specialization of `ProofInputs.UniformPolynomialDigitalEstimate`. -/
theorem digitalEstimateTheorem_coefficientUniform
    (polynomialEstimate : ProofInputs.UniformPolynomialDigitalEstimate)
    (data : Targets.GlobalData) (degree : ℕ) (degree_at_least_two : 2 ≤ degree)
    (leadingLower coefficientPower : ℝ)
    (leadingLower_pos : 0 < leadingLower) (coefficientPower_pos : 0 < coefficientPower) :
    Targets.CoefficientUniformConclusion data degree leadingLower coefficientPower :=
  polynomialEstimate data degree degree_at_least_two leadingLower coefficientPower
    leadingLower_pos coefficientPower_pos

/-- Paper: b:local-window, b:sp-loc. The complete original local theorem, including both degree
regimes, arbitrary finite original data measures, all grids, weights and allowed amplitudes, is
proved without unfinished analytic input assumptions. -/
theorem localWindowTheorem (shape : Targets.LocalShape) (fixed : Targets.LocalFixed shape) :
    Targets.LocalConclusion shape fixed :=
  Local.local_theorem fixed

/-- Paper: b:local-window. The complete local theorem also retains
the actual parameter-tree epsilon, for the later quantitative transfers. -/
theorem localWindowTheorem_atOriginalEpsilon (shape : Targets.LocalShape)
    (fixed : Targets.LocalFixed shape) : Local.LocalConclusionAtOriginalEpsilon fixed :=
  Local.local_at_original_epsilon fixed

end GelfondSarnak
