import GelfondSarnak.Transfer.PolynomialTypeIArithmetic
import GelfondSarnak.Transfer.PolynomialTypeIIArithmetic

/-! # Joint polynomial arithmetic estimates at every smaller outer cutoff

Type I determines an admissible upper cutoff. For each later positive
cutoff below it, Type II is constructed anew on its full original factor
box. The two estimates then share one position exponent, one carry-defect
gain, one constant, and one threshold before all varying input data.
-/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Polynomial Targets Parameters Arithmetic Filter

/-- Paper: a:weight-transfer. The exact Type-I interface
allows a smaller multiplier cutoff and larger nonnegative error and
constant. Its original interval and normalization are unchanged. -/
theorem typeIEstimate_mono_original_parameters
    {X Usmall Ularge Esmall Elarge Csmall Clarge : ℝ} {f : ℕ → ℂ}
    (hX : 0 ≤ X) (hUsmall : 0 ≤ Usmall) (hU : Usmall ≤ Ularge)
    (hEsmall : 0 ≤ Esmall) (hE : Esmall ≤ Elarge)
    (hCsmall : 0 ≤ Csmall) (hC : Csmall ≤ Clarge)
    (estimate : TypeIEstimate X Ularge Esmall Csmall f) :
    TypeIEstimate X Usmall Elarge Clarge f := by
  intro interval m hm hmUpper
  have hU2 : Usmall ^ 2 ≤ Ularge ^ 2 := pow_le_pow_left₀ hUsmall hU 2
  have hinner : 0 ≤ X / (m : ℝ) := div_nonneg hX (Nat.cast_nonneg m)
  have hconstant : 0 ≤ Clarge := hCsmall.trans hC
  calc
    _ ≤ Csmall * (X / (m : ℝ)) * Esmall :=
      estimate interval m hm (hmUpper.trans hU2)
    _ ≤ Clarge * (X / (m : ℝ)) * Esmall :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hinner) hEsmall
    _ ≤ Clarge * (X / (m : ℝ)) * Elarge :=
      mul_le_mul_of_nonneg_left hE (mul_nonneg hconstant hinner)

/-- Paper: a:weight-transfer, a:l2-bilinear. At the
same original Type-II cutoff, enlarging the error and the square-root
constant preserves the full interface and the true column squared norm. -/
theorem typeIIEstimate_mono_original_parameters
    {X U Esmall Elarge Csmall Clarge : ℝ} {f : ℕ → ℂ}
    (hEsmall : 0 ≤ Esmall) (hE : Esmall ≤ Elarge) (hC : Csmall ≤ Clarge)
    (estimate : TypeIIEstimate X U Esmall Csmall f) :
    TypeIIEstimate X U Elarge Clarge f := by
  intro interval M Y hM hY hMU hYU hXY hYX left column hleft
  have hprefactor : Real.sqrt Csmall * (M : ℝ) * Real.sqrt (Y : ℝ) ≤
      Real.sqrt Clarge * (M : ℝ) * Real.sqrt (Y : ℝ) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hC) (Nat.cast_nonneg M))
      (Real.sqrt_nonneg (Y : ℝ))
  have hprefactorNonnegative :
      0 ≤ Real.sqrt Clarge * (M : ℝ) * Real.sqrt (Y : ℝ) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg Clarge) (Nat.cast_nonneg M))
      (Real.sqrt_nonneg (Y : ℝ))
  have hscaled := mul_le_mul hprefactor hE hEsmall hprefactorNonnegative
  exact (estimate interval M Y hM hY hMU hYU hXY hYX left column hleft).trans
    (mul_le_mul_of_nonneg_right hscaled (Real.sqrt_nonneg _))

/-- Paper: b:sp-I, b:sp-II, a:weight-transfer,
b:glob-coefficient-uniformity, b:digital-estimate. The actual polynomial Type-I
and Type-II estimates hold jointly at every later positive cutoff below
one fixed admissible bound. Type II is constructed after that later
cutoff is chosen. One position exponent, one positive bounded gain, one
constant at least one, and one threshold precede every varying original
polynomial, position family, twist, and zero-normalized digit weight. -/
theorem exists_polynomial_joint_arithmetic_estimates
    (data : GlobalData) (degree : ℕ) (hs : 2 ≤ degree)
    (star : Fin data.bases.count) (referencePosition : Fin (data.positionCount star))
    (hindep : ∀ a, a ≠ star →
      ¬ MultiplicativelyDependent (data.bases.base a) (data.bases.base star))
    {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ data.bases.base star)
    (leadingLower coefficientPower : ℝ) (hleadingLower : 0 < leadingLower) :
    ∃ b0 : ℝ, 0 < b0 ∧ b0 ≤ 1 / 4 ∧
      ∀ b : ℝ, 0 < b → b ≤ b0 →
      ∃ epsilon gain C : ℝ,
        0 < epsilon ∧ epsilon ≤ 1 ∧ 0 < gain ∧ gain ≤ 1 / 8 ∧ 1 ≤ C ∧
        ∀ᶠ Xreal : ℝ in atTop,
          ∀ (P : ℝ[X]) (hP : P.natDegree = degree),
          leadingLower ≤ P.coeff degree → P.coeff degree ≤ Xreal ^ epsilon →
          (∀ i < degree, |P.coeff i| ≤ Xreal ^ coefficientPower) →
          ∀ positions : GlobalPosition data,
          (∀ a, Function.Injective (positions a)) →
          (∀ a j, (positions a j : ℝ) ≤ Xreal ^ epsilon) →
          ∀ twist : ℝ[X], twist.natDegree ≤ data.twistDegree →
          ∀ weights : GlobalDigitWeight data, (∀ a j, weights a j 0 = 0) →
          TypeIEstimate Xreal (Xreal ^ b)
            (Xreal ^ (-gain * carryDefect (data.bases.base star)
              (weights star referencePosition))) C
            (digitWeightGlobalPhase data P.eval positions weights twist) ∧
          TypeIIEstimate Xreal (Xreal ^ b)
            (Xreal ^ (-gain * carryDefect (data.bases.base star)
              (weights star referencePosition))) C
            (digitWeightGlobalPhase data P.eval positions weights twist) := by
  obtain ⟨b0, epsilonI, gainI, CI, hb0, hb0Small, hepsilonI, hepsilonIOne,
    hgainI, hCI, htypeI⟩ :=
    exists_typeI_polynomial_arithmetic_estimate data degree hs star referencePosition
      hindep hp hpdvd leadingLower coefficientPower hleadingLower
  refine ⟨b0, hb0, hb0Small, ?_⟩
  intro b hb hbb0
  have hbSmall : b ≤ 1 / 4 := hbb0.trans hb0Small
  obtain ⟨epsilonII, gainII, CII, hepsilonII, _hepsilonIIOne,
    hgainII, hCII, htypeII⟩ :=
    exists_typeII_polynomial_arithmetic_estimate data degree hs star referencePosition
      hindep hp hpdvd hb hbSmall hleadingLower coefficientPower
  let epsilon := min epsilonI epsilonII
  let gain := min (1 / 8 : ℝ) (min gainI gainII)
  let C := 1 + CI + CII
  have hepsilon : 0 < epsilon := lt_min hepsilonI hepsilonII
  have hepsilonIle : epsilon ≤ epsilonI := min_le_left _ _
  have hepsilonIIle : epsilon ≤ epsilonII := min_le_right _ _
  have hepsilonOne : epsilon ≤ 1 := hepsilonIle.trans hepsilonIOne
  have hgain : 0 < gain := lt_min (by norm_num) (lt_min hgainI hgainII)
  have hgainSmall : gain ≤ 1 / 8 := min_le_left _ _
  have hgainIle : gain ≤ gainI := (min_le_right _ _).trans (min_le_left _ _)
  have hgainIIle : gain ≤ gainII := (min_le_right _ _).trans (min_le_right _ _)
  have hCone : 1 ≤ C := by dsimp only [C]; linarith
  have hCIle : CI ≤ C := by dsimp only [C]; linarith
  have hCIIle : CII ≤ C := by dsimp only [C]; linarith
  refine ⟨epsilon, gain, C, hepsilon, hepsilonOne, hgain, hgainSmall, hCone, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), htypeI, htypeII]
    with Xreal hX htypeI htypeII
  intro P hP hleading hleadingUpper hcoefficients positions hinjective hpositions
    twist htwist weights hw
  have hcapI : Xreal ^ epsilon ≤ Xreal ^ epsilonI :=
    Real.rpow_le_rpow_of_exponent_le hX hepsilonIle
  have hcapII : Xreal ^ epsilon ≤ Xreal ^ epsilonII :=
    Real.rpow_le_rpow_of_exponent_le hX hepsilonIIle
  have hpositionsI (a : Fin data.bases.count) (j : Fin (data.positionCount a)) :
      (positions a j : ℝ) ≤ Xreal ^ epsilonI := (hpositions a j).trans hcapI
  have hpositionsII (a : Fin data.bases.count) (j : Fin (data.positionCount a)) :
      (positions a j : ℝ) ≤ Xreal ^ epsilonII := (hpositions a j).trans hcapII
  have hI := htypeI P hP hleading (hleadingUpper.trans hcapI) hcoefficients
    positions hinjective hpositionsI twist htwist weights hw
  have hII := htypeII P hP hleading (hleadingUpper.trans hcapII) hcoefficients
    positions hinjective hpositionsII twist htwist weights hw
  let defect := carryDefect (data.bases.base star) (weights star referencePosition)
  have hdefect : 0 ≤ defect := carryDefect_nonneg _ _
  have herrorI : Xreal ^ (-gainI * defect) ≤ Xreal ^ (-gain * defect) := by
    apply Real.rpow_le_rpow_of_exponent_le hX
    have hproduct := mul_le_mul_of_nonneg_right hgainIle hdefect
    linarith
  have herrorII : Xreal ^ (-gainII * defect) ≤ Xreal ^ (-gain * defect) := by
    apply Real.rpow_le_rpow_of_exponent_le hX
    have hproduct := mul_le_mul_of_nonneg_right hgainIIle hdefect
    linarith
  have hXnonnegative : 0 ≤ Xreal := zero_le_one.trans hX
  have hcutoff : Xreal ^ b ≤ Xreal ^ b0 :=
    Real.rpow_le_rpow_of_exponent_le hX hbb0
  refine ⟨?_, ?_⟩
  · exact typeIEstimate_mono_original_parameters hXnonnegative
      (Real.rpow_nonneg hXnonnegative b) hcutoff
      (Real.rpow_nonneg hXnonnegative _) herrorI hCI.le hCIle hI
  · exact typeIIEstimate_mono_original_parameters
      (Real.rpow_nonneg hXnonnegative _) herrorII hCIIle hII

end GelfondSarnak.Transfer
