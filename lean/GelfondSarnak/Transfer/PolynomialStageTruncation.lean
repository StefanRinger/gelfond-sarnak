module

public import GelfondSarnak.Transfer.PolynomialTruncation

@[expose] public section

/-! # Uniform top-modulus bounds at the original dyadic centers

The original multiplier and position ranges put every input into the
existing polynomial box with exponent `kappa + 1`. One full power of the
outer scale is reserved beyond the coefficient and input growth. The
actual ceiling top moduli then truncate every original polynomial input
at every member of a previously fixed finite stage family. The threshold
precedes the polynomial, all its coefficients, and every original center.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Polynomial Parameters Targets Filter

/-- The coefficient and input growth exponent, with one full power of slack. -/
def polynomialStageTruncationExponent (degree : ℕ) (coefficientExponent kappa : ℝ) : ℝ :=
  coefficientExponent + (kappa + 1) * (degree : ℝ) + 1

/-- An explicit finite window length, chosen before any original input. -/
def polynomialStageTruncationLength {Stage : Type*} [Fintype Stage]
    (degree : ℕ) (coefficientExponent kappa : ℝ) (zeta : Stage → ℝ) : ℝ :=
  1 + ∑ stage, polynomialStageTruncationExponent degree coefficientExponent kappa / zeta stage

/-- Paper: b:sp-pol, b:glob-coefficient-uniformity. The explicit
finite length is positive and gives the full one-power reserve at every
fixed positive stage exponent, including an empty family of stages. -/
theorem polynomialStageTruncationLength_bounds {Stage : Type*} [Fintype Stage]
    (degree : ℕ) {coefficientExponent kappa : ℝ}
    (hcoefficient : 0 ≤ coefficientExponent) (hkappa : 0 ≤ kappa)
    (zeta : Stage → ℝ) (hzeta : ∀ stage, 0 < zeta stage) :
    0 < polynomialStageTruncationLength degree coefficientExponent kappa zeta ∧
      ∀ stage, polynomialStageTruncationExponent degree coefficientExponent kappa <
        zeta stage * polynomialStageTruncationLength degree coefficientExponent kappa zeta := by
  have hexponent : 0 < polynomialStageTruncationExponent degree coefficientExponent kappa := by
    unfold polynomialStageTruncationExponent
    positivity
  have hterm (stage : Stage) :
      0 ≤ polynomialStageTruncationExponent degree coefficientExponent kappa / zeta stage :=
    div_nonneg hexponent.le (hzeta stage).le
  have hsum : 0 ≤ ∑ stage, polynomialStageTruncationExponent degree coefficientExponent kappa /
      zeta stage := Finset.sum_nonneg (fun stage _ => hterm stage)
  constructor
  · unfold polynomialStageTruncationLength
    linarith
  · intro stage
    have hsingle := Finset.single_le_sum (f := fun other : Stage =>
      polynomialStageTruncationExponent degree coefficientExponent kappa / zeta other)
      (fun other _ => hterm other) (Finset.mem_univ stage)
    have hproduct := (div_le_iff₀ (hzeta stage)).mp hsingle
    unfold polynomialStageTruncationLength
    nlinarith [hzeta stage]

/-- Paper: b:sp-pol, b:sp-bil, b:glob-coefficient-uniformity.
The whole original multiplier range up to `2 Y^kappa` and every original
position at most `Y` fit the literal existing box with `X = Y^(kappa+1)`. -/
theorem original_multiplier_scale_bounds {Y kappa multiplier position : ℝ}
    (hY : 1 ≤ Y) (hkappa : 0 ≤ kappa)
    (hmultiplier : multiplier ≤ 2 * Y ^ kappa) (hposition : position ≤ Y) :
    multiplier * Y ≤ 2 * Y ^ (kappa + 1) ∧ position ≤ Y ^ (kappa + 1) := by
  have hYpositive : 0 < Y := zero_lt_one.trans_le hY
  have hYpower : Y ≤ Y ^ (kappa + 1) := by
    calc
      Y = Y ^ (1 : ℝ) := (Real.rpow_one Y).symm
      _ ≤ Y ^ (kappa + 1) :=
        Real.rpow_le_rpow_of_exponent_le hY (by linarith)
  refine ⟨?_, hposition.trans hYpower⟩
  calc
    multiplier * Y ≤ (2 * Y ^ kappa) * Y :=
      mul_le_mul_of_nonneg_right hmultiplier hYpositive.le
    _ = 2 * Y ^ (kappa + 1) := by
      rw [Real.rpow_add hYpositive, Real.rpow_one]
      ring

/-- Paper: b:sp-pol, b:glob-coefficient-uniformity. At one fixed
stage every original dyadic center has the true strict floor bound below
every actual ceiling top modulus. All polynomial coefficients and the
full multiplier range are chosen after the common scale threshold. -/
theorem eventually_uniform_polynomial_original_center_truncation {shape : LocalShape}
    (fixed : LocalFixed shape) (degree : ℕ) (coefficientExponent kappa zeta : ℝ)
    (hkappa : 0 ≤ kappa) (hzeta : 0 < zeta)
    (hwindow : polynomialStageTruncationExponent degree coefficientExponent kappa ≤
      zeta * fixed.windowLength) :
    ∀ᶠ Y : ℝ in atTop, ∀ P : ℝ[X], P.natDegree = degree →
      (∀ i ≤ degree, |P.coeff i| ≤ Y ^ coefficientExponent) →
      ∀ multiplier center position : ℝ,
      1 ≤ multiplier → multiplier ≤ 2 * Y ^ kappa →
      Y ≤ center → center ≤ 2 * Y → 0 ≤ position → position ≤ Y →
      ∀ a : Fin shape.baseCount,
        Int.floor (P.eval (multiplier * center + position)) <
          (localBaseRadix fixed (localEpsilon fixed) (Y ^ zeta) a : ℤ) ^
            localUpperHeight fixed (localEpsilon fixed) (Y ^ zeta) a := by
  have hmargin : coefficientExponent + (kappa + 1) * (degree : ℝ) <
      zeta * fixed.windowLength := by
    unfold polynomialStageTruncationExponent at hwindow
    linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_uniform_original_polynomial_truncation fixed degree coefficientExponent
      (kappa + 1) zeta (by linarith) hzeta hmargin,
    (tendsto_rpow_atTop hzeta).eventually (eventual_local_radix_bounds fixed)]
      with Y hY htruncation hradix
  intro P hP hcoeff multiplier center position hm hmheight hcenter hcenterUpper hposition hpositionUpper a
  have hbox := original_multiplier_scale_bounds hY hkappa hmheight hpositionUpper
  have hQ : 2 ≤ localBaseRadix fixed (localEpsilon fixed) (Y ^ zeta) a := by
    have hfour := (hradix.2 a).2.2
    omega
  have hshift : |(0 : ℝ)| ≤ Y / 2 := by
    rw [abs_zero]
    exact div_nonneg (zero_le_one.trans hY) (by norm_num)
  simpa only [add_zero] using
    htruncation P hP.le hcoeff (Y ^ (kappa + 1)) multiplier center position 0
      hcenter hcenterUpper hm hbox.1 hposition hbox.2 hshift le_rfl a hQ

/-- Paper: b:sp-pol, b:glob-coefficient-uniformity. One threshold
truncates the same original polynomial at every member of a finite stage
family. The fixed configurations and their one-power window reserves
precede the polynomial, multiplier, original center and position. -/
theorem eventually_uniform_polynomial_stage_truncation {Stage : Type*} [Fintype Stage]
    {shape : Stage → LocalShape} (fixed : ∀ stage, LocalFixed (shape stage))
    (degree : ℕ) (coefficientExponent kappa : ℝ) (zeta : Stage → ℝ)
    (hkappa : 0 ≤ kappa) (hzeta : ∀ stage, 0 < zeta stage)
    (hwindow : ∀ stage, polynomialStageTruncationExponent degree coefficientExponent kappa ≤
      zeta stage * (fixed stage).windowLength) :
    ∀ᶠ Y : ℝ in atTop, ∀ P : ℝ[X], P.natDegree = degree →
      (∀ i ≤ degree, |P.coeff i| ≤ Y ^ coefficientExponent) →
      ∀ multiplier center position : ℝ,
      1 ≤ multiplier → multiplier ≤ 2 * Y ^ kappa →
      Y ≤ center → center ≤ 2 * Y → 0 ≤ position → position ≤ Y →
      ∀ (stage : Stage) (a : Fin (shape stage).baseCount),
        Int.floor (P.eval (multiplier * center + position)) <
          (localBaseRadix (fixed stage) (localEpsilon (fixed stage)) (Y ^ zeta stage) a : ℤ) ^
            localUpperHeight (fixed stage) (localEpsilon (fixed stage)) (Y ^ zeta stage) a := by
  have hstage (stage : Stage) := eventually_uniform_polynomial_original_center_truncation
    (fixed stage) degree coefficientExponent kappa (zeta stage) hkappa (hzeta stage) (hwindow stage)
  filter_upwards [eventually_all.mpr hstage] with Y htruncation
  intro P hP hcoeff multiplier center position hm hmheight hcenter hcenterUpper hposition hpositionUpper
    stage a
  exact htruncation stage P hP hcoeff multiplier center position hm hmheight
    hcenter hcenterUpper hposition hpositionUpper a

/-- Paper: b:sp-pol, b:glob-coefficient-uniformity. The explicit
finite length supplies all simultaneous top-modulus reserves directly;
enlarging it to meet the lower-grid geometry preserves the conclusion. -/
theorem eventually_uniform_polynomial_stage_truncation_of_explicit_length
    {Stage : Type*} [Fintype Stage] {shape : Stage → LocalShape}
    (fixed : ∀ stage, LocalFixed (shape stage)) (degree : ℕ)
    (coefficientExponent kappa : ℝ) (zeta : Stage → ℝ)
    (hcoefficient : 0 ≤ coefficientExponent) (hkappa : 0 ≤ kappa)
    (hzeta : ∀ stage, 0 < zeta stage)
    (hlength : ∀ stage, polynomialStageTruncationLength degree coefficientExponent kappa zeta ≤
      (fixed stage).windowLength) :
    ∀ᶠ Y : ℝ in atTop, ∀ P : ℝ[X], P.natDegree = degree →
      (∀ i ≤ degree, |P.coeff i| ≤ Y ^ coefficientExponent) →
      ∀ multiplier center position : ℝ,
      1 ≤ multiplier → multiplier ≤ 2 * Y ^ kappa →
      Y ≤ center → center ≤ 2 * Y → 0 ≤ position → position ≤ Y →
      ∀ (stage : Stage) (a : Fin (shape stage).baseCount),
        Int.floor (P.eval (multiplier * center + position)) <
          (localBaseRadix (fixed stage) (localEpsilon (fixed stage)) (Y ^ zeta stage) a : ℤ) ^
            localUpperHeight (fixed stage) (localEpsilon (fixed stage)) (Y ^ zeta stage) a := by
  apply eventually_uniform_polynomial_stage_truncation fixed degree coefficientExponent kappa zeta
    hkappa hzeta
  intro stage
  exact ((polynomialStageTruncationLength_bounds degree hcoefficient hkappa zeta hzeta).2 stage).le.trans
    (mul_le_mul_of_nonneg_left (hlength stage) (hzeta stage).le)

/-- Paper: b:sp-pol, b:glob-coefficient-uniformity. The original
Type-I multiplier cap `Y^kappa` is included with the same window reserve
and the same original-center truncation at every fixed stage. -/
theorem eventually_uniform_polynomial_typeI_stage_truncation
    {Stage : Type*} [Fintype Stage] {shape : Stage → LocalShape}
    (fixed : ∀ stage, LocalFixed (shape stage)) (degree : ℕ)
    (coefficientExponent kappa : ℝ) (zeta : Stage → ℝ)
    (hkappa : 0 ≤ kappa) (hzeta : ∀ stage, 0 < zeta stage)
    (hwindow : ∀ stage, polynomialStageTruncationExponent degree coefficientExponent kappa ≤
      zeta stage * (fixed stage).windowLength) :
    ∀ᶠ Y : ℝ in atTop, ∀ P : ℝ[X], P.natDegree = degree →
      (∀ i ≤ degree, |P.coeff i| ≤ Y ^ coefficientExponent) →
      ∀ multiplier center position : ℝ,
      1 ≤ multiplier → multiplier ≤ Y ^ kappa →
      Y ≤ center → center ≤ 2 * Y → 0 ≤ position → position ≤ Y →
      ∀ (stage : Stage) (a : Fin (shape stage).baseCount),
        Int.floor (P.eval (multiplier * center + position)) <
          (localBaseRadix (fixed stage) (localEpsilon (fixed stage)) (Y ^ zeta stage) a : ℤ) ^
            localUpperHeight (fixed stage) (localEpsilon (fixed stage)) (Y ^ zeta stage) a := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_uniform_polynomial_stage_truncation fixed degree coefficientExponent kappa zeta
      hkappa hzeta hwindow] with Y hY htruncation
  intro P hP hcoeff multiplier center position hm hmheight hcenter hcenterUpper hposition hpositionUpper
  have hmheight' : multiplier ≤ 2 * Y ^ kappa :=
    hmheight.trans (by nlinarith [Real.rpow_nonneg (zero_le_one.trans hY) kappa])
  exact htruncation P hP hcoeff multiplier center position hm hmheight'
    hcenter hcenterUpper hposition hpositionUpper

end GelfondSarnak.Transfer
