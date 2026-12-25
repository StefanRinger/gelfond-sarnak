import GelfondSarnak.Targets.AllModuli
import GelfondSarnak.Transfer.PolynomialInputBounds

/-!
# The global theorem with a parameter for the input class

Restricting the outer input quantifier allows the polynomial and nonintegral-power proofs to
share one target. The constants for each fixed input retain their original
quantifier order.

The elementary implications below relate the statements to each other. In
particular, a hypothesis of `GlobalForInputs` still contains the digital estimate itself
and is not an analytic proof of the digital estimate.
-/

set_option autoImplicit false

namespace GelfondSarnak.Targets

noncomputable section

open Filter

/-- Paper: def:inputs. The polynomial part of the input type. -/
def polynomialInputs : AdmissibleInput → Prop
  | .polynomial _ _ _ => True
  | .power _ _ _ _ _ => False

/-- Paper: def:inputs. The nonintegral-power part of the input type. -/
def powerInputs : AdmissibleInput → Prop
  | .polynomial _ _ _ => False
  | .power _ _ _ _ _ => True

/-- Paper: def:inputs. Both original classes of fixed inputs. -/
def allInputs : AdmissibleInput → Prop := fun _ => True

/-- Paper: b:digital-estimate, global:uniform. Only the outer input quantifier is parameterized. In
particular, the full frequency-sensitive gain, all five weights, all progression moduli, every twist
coefficient and the original zero extension remain in `GlobalConclusion`. Proved for all inputs as
`allInputs_globalForInputs` in `Power/PowerGlobalConclusion.lean`. -/
def GlobalForInputs (inputs : AdmissibleInput → Prop) : Prop :=
  ∀ (data : GlobalData) (input : AdmissibleInput),
    inputs input → GlobalConclusion data input

/-- Paper: b:digital-estimate. Restricting the input class changes no
quantifier inside the original global conclusion. -/
theorem GlobalForInputs.mono {first second : AdmissibleInput → Prop}
    (estimate : GlobalForInputs second)
    (included : ∀ input, first input → second input) : GlobalForInputs first :=
  fun data input hinput => estimate data input (included input hinput)

/-- Paper: b:digital-estimate. The two fixed-input classes combine without
requiring a shared set of constants for different inputs. -/
theorem GlobalForInputs.union {first second : AdmissibleInput → Prop}
    (hfirst : GlobalForInputs first) (hsecond : GlobalForInputs second) :
    GlobalForInputs (fun input => first input ∨ second input) := by
  intro data input hinput
  rcases hinput with hinput | hinput
  · exact hfirst data input hinput
  · exact hsecond data input hinput

/-- Paper: b:digital-estimate. The estimate for all inputs, in the form with a parameter for
the input class, is equivalent to `ProofInputs.GlobalDigitalEstimate`. -/
theorem globalForInputs_all_iff :
    GlobalForInputs allInputs ↔ ProofInputs.GlobalDigitalEstimate := by
  constructor
  · intro estimate data input
    exact estimate data input True.intro
  · intro estimate data input _
    exact estimate data input

/-- Paper: b:digital-estimate. Separate proofs for the two original input
constructors suffice for the unchanged global assumption. -/
theorem globalDigitalEstimate_of_polynomial_and_power
    (polynomialEstimate : GlobalForInputs polynomialInputs)
    (powerEstimate : GlobalForInputs powerInputs) :
    ProofInputs.GlobalDigitalEstimate := by
  intro data input
  cases input with
  | polynomial polynomial hdegree hleading =>
      exact polynomialEstimate data (.polynomial polynomial hdegree hleading) True.intro
  | power scale exponent hscale hexponent hnoninteger =>
      exact powerEstimate data (.power scale exponent hscale hexponent hnoninteger) True.intro

/-- Paper: master:B. The Fourier argument needs the digital estimate only for the
input actually used by the word problem. The displayed global estimate remains an explicit input. -/
theorem mainConclusion_of_globalForInputs {inputs : AdmissibleInput → Prop}
    (estimate : GlobalForInputs inputs) (data : MainData) (hinput : inputs data.input) :
    MainConclusion data :=
  mainConclusion_of_global data (estimate (mainGlobalData data) data.input hinput)

/-- Paper: b:thm-all-moduli, allmod:formula.
The actual residue-count main term and the prime-start error are preserved
when the global hypothesis is restricted to the input under consideration. -/
theorem allModuliConclusion_of_globalForInputs {inputs : AdmissibleInput → Prop}
    (estimate : GlobalForInputs inputs) (data : AllModuliData)
    (hinput : inputs data.input) : AllModuliConclusion data :=
  allModuliConclusion_of_global data (estimate (allModuliGlobalData data) data.input hinput)

/-- Paper: b:glob-coefficient-uniformity.
Every fixed polynomial eventually belongs to the exact coefficient class
with any positive growth exponents. The threshold may depend on the fixed
polynomial; no coefficient-uniform estimate is inferred in the other direction. -/
theorem fixedPolynomial_eventually_coefficientBounds (polynomial : Polynomial ℝ)
    {leadingLower coefficientPower epsilon : ℝ}
    (hleading : leadingLower ≤ polynomial.leadingCoeff)
    (hcoefficientPower : 0 < coefficientPower) (hepsilon : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop,
      CoefficientBounds polynomial.natDegree leadingLower coefficientPower epsilon N
        polynomial := by
  have hlead : Tendsto (fun N : ℕ => Real.rpow (N : ℝ) epsilon) atTop atTop :=
    (tendsto_rpow_atTop hepsilon).comp tendsto_natCast_atTop_atTop
  have hcoeff : Tendsto (fun N : ℕ => Real.rpow (N : ℝ) coefficientPower) atTop atTop :=
    (tendsto_rpow_atTop hcoefficientPower).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlead.eventually (eventually_ge_atTop polynomial.leadingCoeff),
    hcoeff.eventually
      (eventually_ge_atTop (Transfer.fixedPolynomialCoefficientBound polynomial))]
    with N hleadN hcoeffN
  refine ⟨rfl, hleading, hleadN, ?_⟩
  intro k hk
  exact (Transfer.coeff_le_fixedPolynomialCoefficientBound polynomial hk.le).trans hcoeffN

/-- Paper: b:digital-estimate, b:glob-coefficient-uniformity.
The coefficient-uniform conclusion specializes to each fixed polynomial,
after enlarging only the starting scale. The converse, uniformity in the
coefficients, does not follow from this argument. -/
theorem globalConclusion_polynomial_of_coefficientUniform (data : GlobalData)
    (polynomial : Polynomial ℝ) (hdegree : 2 ≤ polynomial.natDegree)
    (hleading : 0 < polynomial.leadingCoeff)
    {leadingLower coefficientPower : ℝ}
    (hleadingLower : leadingLower ≤ polynomial.leadingCoeff)
    (hcoefficientPower : 0 < coefficientPower)
    (uniform : CoefficientUniformConclusion data polynomial.natDegree
      leadingLower coefficientPower) :
    GlobalConclusion data (.polynomial polynomial hdegree hleading) := by
  obtain ⟨epsilon, c, C₀, C₁, N₀, hepsilon, hc, hC₀, hC₁, hN₀, huniform⟩ := uniform
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (fixedPolynomial_eventually_coefficientBounds polynomial hleadingLower
      hcoefficientPower hepsilon)
  refine ⟨epsilon, c, C₀, C₁, max N₀ N₁, hepsilon, hc, hC₀, hC₁,
    hN₀.trans (Nat.le_max_left _ _), ?_⟩
  intro N hN
  exact huniform N ((Nat.le_max_left _ _).trans hN) polynomial
    (hN₁ N ((Nat.le_max_right _ _).trans hN))

/-- Paper: b:digital-estimate, b:glob-coefficient-uniformity. The coefficient-uniform
estimate gives the polynomial instance of the global digital estimate. -/
theorem globalForInputs_polynomial_of_uniform
    (uniform : ProofInputs.UniformPolynomialDigitalEstimate) :
    GlobalForInputs polynomialInputs := by
  intro data input hinput
  cases input with
  | polynomial polynomial hdegree hleading =>
      exact globalConclusion_polynomial_of_coefficientUniform data polynomial hdegree hleading
        (le_refl polynomial.leadingCoeff) (by norm_num : (0 : ℝ) < 1)
        (uniform data polynomial.natDegree hdegree polynomial.leadingCoeff 1 hleading
          (by norm_num))
  | power scale exponent hscale hexponent hnoninteger =>
      exact False.elim hinput

end
end GelfondSarnak.Targets
