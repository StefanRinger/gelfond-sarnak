module

public import GelfondSarnak.Transfer.PolynomialRows.TypeIConnection.OriginalRows

@[expose] public section

/-! # Uniform Type-I selected-phase avoidance -/

section LeadingPhaseAvoidance

/-! # The complete actual Type-I scalar-to-avoidance connection

The sole original multiplier, one actual grid and one row representation
are used throughout. The monomial calculation proves every scalar test
without an exceptional multiplier. All geometric inputs of the
three-case avoidance theorem come from the same rounded grid.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters TestGeometry Targets Connection

/-- Paper: b:glob-coefficient-uniformity, b:mb-slopeleading, b:mb-slopedifference, b:sp-scalar. One leading lower bound fixes the complete
Type-I avoidance threshold before the original polynomial is chosen.
The literal combined leading-coefficient/multiplier scale is retained. -/
theorem eventually_typeI_phase_avoidance_uniform_of_scale_bound (data : GlobalData) (degree cutoff B : ℕ)
    (hdegree : 1 ≤ degree) (hs : 2 ≤ degree) (hcutoff : degree ≤ cutoff)
    (hB : cutoff + 10 ≤ B)
    (hcard : Fintype.card (OriginalLabel (TypeILabel data degree hdegree) (Fin 1) cutoff) ≤ B)
    {leadingLower : ℝ} (hleadingLower : 0 < leadingLower)
    (fixed : LocalFixed (globalLocalShape data degree 1 hdegree (Or.inl rfl)))
    (hretained : fixed.retained = {fixed.reference})
    (hindep : ∀ a, a ≠ fixed.reference.2.1 →
      ¬ MultiplicativelyDependent (data.bases.base a) (data.bases.base fixed.reference.2.1))
    {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ data.bases.base fixed.reference.2.1)
    {epsilon tau zeta : ℝ} (hepsilon : 0 < epsilon)
    (hepsSmall : epsilon ≤ 1 / 1000)
    (heps : epsilon ≤ testOmega degree (primeProportion (data.bases.base fixed.reference.2.1) p)
      (baseSeparation data.bases.base fixed.reference.2.1) ^ 4)
    (hheight : ∀ a, fixed.heightScale a = bottomExponent fixed.reference.2.1 degree
      (testRho degree (primeProportion (data.bases.base fixed.reference.2.1) p))
      (testAlpha degree (primeProportion (data.bases.base fixed.reference.2.1) p)) (1 / 10 : ℝ) a)
    (homega : rowOmega cutoff ≤ testOmega degree
      (primeProportion (data.bases.base fixed.reference.2.1) p)
      (baseSeparation data.bases.base fixed.reference.2.1))
    (hC : modulusConstant data.bases.count degree ≤ (weightC cutoff : ℝ))
    (htau : 0 < tau) (hzeta : 0 < zeta)
    (hsmall : zeta ≤ tau / (1000 * B * weightF cutoff B)) :
    ∀ᶠ Y : ℝ in atTop, ∀ P : ℝ[X], P.natDegree ≤ degree →
      leadingLower ≤ P.coeff degree → ∀ grid : LocalGrid fixed epsilon (Y ^ zeta),
      (∀ a, grid.lowerHeight a =
        ceilingHeight (localBaseRadix fixed epsilon (Y ^ zeta) a) (Y ^ zeta) (fixed.heightScale a)) →
      grid.retainedHeight = selectedHeight (localRadix fixed epsilon (Y ^ zeta)) (Y ^ zeta)
        (testAlpha degree (primeProportion (data.bases.base fixed.reference.2.1) p)) (1 / 10 : ℝ) →
      let omega := testOmega degree (primeProportion (data.bases.base fixed.reference.2.1) p)
        (baseSeparation data.bases.base fixed.reference.2.1)
      let rho := testRho degree (primeProportion (data.bases.base fixed.reference.2.1) p)
      let R : ℕ := p ^ primeScaleHeight p (Y ^ zeta) rho
      let M := polynomialBottomModuli fixed epsilon (Y ^ zeta)
      ∀ L : ℕ, 1 ≤ L → grid.commonModulus = L * bottomLCM M →
        Nat.ModEq R (L * (bottomLCM M / M fixed.reference.2.1)) 1 →
        (∀ a, a ≠ fixed.reference.2.1 → M a ∣ grid.commonModulus / R) →
        (grid.commonModulus : ℝ) ≤ (Y ^ zeta) ^ modulusConstant data.bases.count degree →
      ∀ (H : ℕ) (positions : GlobalPosition data),
        (∀ a, Function.Injective (positions a)) →
        (∀ a j, (positions a j : ℝ) ≤ (Y ^ zeta) ^ (omega ^ 4)) →
      ∀ m : ℕ, 1 ≤ m →
        P.coeff degree * (m : ℝ) ^ degree ≤ (Y ^ zeta) ^
          (testAlpha degree (primeProportion (data.bases.base fixed.reference.2.1) p) / 1000) →
      ∀ (active : Finset (OriginalLabel (TypeILabel data degree hdegree) (Fin 1) cutoff))
        (representation : RowRepresentation (typeIRows data degree cutoff hdegree P positions m)
          (originalOrder cutoff) active),
        RepresentationControl representation cutoff Y ((Y ^ zeta) ^ (rowOmega cutoff ^ 4))
          (Y ^ (-40 * cutoff * tau)) →
      ∀ n : ℤ, Y / 2 ≤ (n : ℝ) → (n : ℝ) ≤ 3 * Y →
        RowNonresonance
          (fun v : active => (typeIRows data degree cutoff hdegree P positions m v).eval (n : ℝ))
          ((Y ^ zeta) ^ (weightF cutoff B : ℝ)) (Y ^ (-tau)) →
      ∀ i : lowerTestFamily H (localRadix fixed epsilon (Y ^ zeta))
          (fun label : TypeILabel data degree hdegree => grid.lowerHeight label.2.1) (LocalNear grid),
      ∀ z : ℤ, z ≠ 0 → |(z : ℝ)| ≤ (Y ^ zeta) ^ (10 * rowOmega cutoff) →
        LinearRowAvoidance
          (fun v : active => (typeIRows data degree cutoff hdegree P positions m v).eval (n : ℝ))
          (fun v : active => linearConstraintMultiplier cutoff representation.denominator (originalOrder cutoff v.val))
          ((Y ^ zeta) ^ (40 * (weightG cutoff B : ℝ)))
          ((z : ℝ) * selectedSlopeBeta degree (P.coeff degree)
            (fun label : TypeILabel data degree hdegree => (m : ℝ))
            (fun label : TypeILabel data degree hdegree => (positions label.2.1 label.2.2 : ℝ))
            (constraintDenominator cutoff representation.denominator) ((grid.commonModulus / R : ℕ) : ℝ)
            (typeIModulus data degree hdegree grid) fixed.reference grid.targetModulus i.val)
          (Y ^ (-(3 * tau / 2))) := by
  have hr : 1 ≤ cutoff := hdegree.trans hcutoff
  have hlambda := primeProportion_pos (data.bases.base_ge_two fixed.reference.2.1) hp hpdvd
  have hlambda1 := (primeProportion_bounds (data.bases.base_ge_two fixed.reference.2.1) p).2
  have hsep := baseSeparation_pos data.bases.base data.bases.base_ge_two fixed.reference.2.1 hindep
  have hstarHeight : fixed.heightScale fixed.reference.2.1 = (1 / 10 : ℝ) +
      testAlpha degree (primeProportion (data.bases.base fixed.reference.2.1) p) := by
    simpa only [bottomExponent, ite_true] using hheight fixed.reference.2.1
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop hzeta).eventually (eventually_gt_atTop (1 : ℝ)),
    (tendsto_rpow_atTop hzeta).eventually
      (eventual_family_radix_bounds data.bases.base data.bases.base_ge_two fixed.reference.2.1 hepsilon),
    (tendsto_rpow_atTop hzeta).eventually
      (eventually_actual_grid_residue_cases fixed hs hp hpdvd hepsilon hsep
        (by norm_num : (0 : ℝ) ≤ 1 / 10) heps hstarHeight),
    (tendsto_rpow_atTop hzeta).eventually
      (eventually_actual_grid_integral_complements fixed hs hp hpdvd hepsilon hsep (by norm_num : (1 / 10 : ℝ) ≤ 1 / 10) heps hheight),
    (tendsto_rpow_atTop hzeta).eventually
      (eventually_typeI_actual_scalar_good_uniform data degree cutoff hdegree hs hcutoff hleadingLower
        fixed hretained hp hpdvd hindep hepsilon hepsSmall heps homega hstarHeight),
    eventually_all_selected_phase_avoidance
      (κ := OriginalLabel (TypeILabel data degree hdegree) (Fin 1) cutoff)
      (Label := TypeILabel data degree hdegree) degree cutoff data.bases.count B hs hr hB hcard
      hlambda hlambda1 hsep homega hC htau hzeta hsmall]
    with Y hY hN hradix hcases hcomplements hscalar havoid
  intro P hP hleadingBound grid hlower htarget
  dsimp only
  intro L hL hcommon hmod hforeign hMsize H positions hinjective hpositions m hm hmheight
    active representation control n hnLow hnHigh hnonres i z hz0 hz
  let omega := testOmega degree (primeProportion (data.bases.base fixed.reference.2.1) p)
    (baseSeparation data.bases.base fixed.reference.2.1)
  let rho := testRho degree (primeProportion (data.bases.base fixed.reference.2.1) p)
  let R : ℕ := p ^ primeScaleHeight p (Y ^ zeta) rho
  have hQsize : (localRadix fixed epsilon (Y ^ zeta) : ℝ) ≤ (Y ^ zeta) ^ epsilon := by
    rw [localRadix_eq_selected fixed epsilon (Y ^ zeta)]
    have hh := (hradix fixed.reference.2.1).2.1
    simpa only [globalLocalShape, repeatedRadix_selected (data.bases.base_ge_two _)] using hh
  have hQ : 2 ≤ localRadix fixed epsilon (Y ^ zeta) := by
    rw [localRadix_eq_selected fixed epsilon (Y ^ zeta)]
    have hh := (hradix fixed.reference.2.1).2.2.1
    rw [repeatedRadix_selected (data.bases.base_ge_two _)] at hh
    exact (by norm_num : (2 : ℕ) ≤ 4).trans hh
  have hQheight : (localRadix fixed epsilon (Y ^ zeta) : ℝ) ≤ (Y ^ zeta) ^ (omega ^ 4) :=
    hQsize.trans (Real.rpow_le_rpow_of_exponent_le hN.le heps)
  have hR : 1 ≤ R := pow_pos hp.pos _
  have hRheight : (R : ℝ) ≤ Y ^ zeta := by
    have hh := polynomial_returnModulus_bound fixed hs hp hpdvd hN.le
    apply hh.trans
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hN.le (by norm_num : (19 / 25 : ℝ) ≤ 1)
  have hgeometry := hcases grid hlower htarget
  obtain ⟨c, hc, hcstar, hcstarBound⟩ := actual_grid_integral_complement_family grid R
    (hcomplements grid hlower L hL hcommon hmod hforeign)
  have htargetSize : |(gridScalarTargetResidue grid : ℝ) / R| ≤
      (Y ^ zeta) ^ (-(3 * testAlpha degree (primeProportion (data.bases.base fixed.reference.2.1) p))) := by
    rw [abs_of_nonneg (by positivity)]
    simpa only [globalLocalShape, R, rho, neg_mul] using hgeometry.1
  have htestGeometry (j : lowerTestFamily H (localRadix fixed epsilon (Y ^ zeta))
      (fun label : TypeILabel data degree hdegree => grid.lowerHeight label.2.1) (LocalNear grid)) :=
    (lowerTestFamily_original_cases
      (fun label : TypeILabel data degree hdegree => grid.lowerHeight label.2.1) (LocalNear grid) j).2.1
  have hscalars (j : lowerTestFamily H (localRadix fixed epsilon (Y ^ zeta))
      (fun label : TypeILabel data degree hdegree => grid.lowerHeight label.2.1) (LocalNear grid))
      (w : ℤ) (hw0 : w ≠ 0) (hw : |(w : ℝ)| ≤ (Y ^ zeta) ^ (10 * omega)) :=
    hscalar P hP hleadingBound grid hlower htarget positions hinjective hpositions m hm hmheight
      active representation control.height n H j w hw0 hw
  have hzFull : |(z : ℝ)| ≤ (Y ^ zeta) ^ (10 * omega) :=
    hz.trans (Real.rpow_le_rpow_of_exponent_le hN.le (by nlinarith [homega]))
  have result := havoid (typeIRows data degree cutoff hdegree P positions m)
    (originalOrder cutoff) active representation control H (localRadix fixed epsilon (Y ^ zeta))
    grid.commonModulus R (gridScalarTargetResidue grid) (by omega) hR hRheight hQheight hMsize
    (fun label : TypeILabel data degree hdegree => grid.lowerHeight label.2.1) (LocalNear grid)
    (fun label : TypeILabel data degree hdegree => (m : ℝ))
    (typeIPosition data degree hdegree positions) (typeIModulus data degree hdegree grid)
    fixed.reference grid.targetModulus (P.coeff degree) ((grid.commonModulus / R : ℕ) : ℝ)
    (fun label => originalDerivativeLabel cutoff label degree hs hcutoff) (Sum.inr fixed.reference.1)
    (fun label : TypeILabel data degree hdegree => gridScalarResidue grid label.2.1)
    (fun label h => c label.2.1 h) (c fixed.reference.2.1 grid.retainedHeight) n hnLow hnHigh
    (fun label => typeIRows_leading_eval data degree cutoff hdegree hs hcutoff
      P hP positions m label (n : ℝ))
    (typeIRows_difference_eval data degree cutoff hdegree P positions m fixed.reference.1 (n : ℝ))
    hcstar hcstarBound htargetSize
    (by
      intro j
      have hj := htestGeometry j
      have hg := hgeometry.2.1 j.val.label.2.1 j.val.height hj
      refine ⟨(hc _ _ hj).1, gridScalarResidue_le_commonModulus grid _ _, (hc _ _ hj).2,
        typeIPosition_sub_bound data degree hdegree positions hpositions j.val.label fixed.reference, ?_, ?_⟩
      · intro hsmallDelta
        rw [abs_of_nonneg (by positivity)]
        simpa only [globalLocalShape, R, rho, neg_mul] using hg.1 hsmallDelta
      · intro hlargeDelta
        rw [abs_of_nonneg (by positivity)]
        simpa only [globalLocalShape, R, rho, neg_mul] using hg.2 (lt_of_not_ge hlargeDelta))
    hnonres hscalars i z hz0 hzFull
  simpa only [typeIPosition, Int.cast_natCast] using result

/-- Paper: b:mb-slopeleading, b:mb-slopedifference, b:sp-scalar.
The actual original Type-I polynomial rows satisfy every lower-test
leading-phase avoidance condition for every allowed original multiplier.
The same rounded grid and same selected representation occur in every
test; no scalar-good-set hypothesis or exceptional multiplier remains. -/
theorem eventually_typeI_phase_avoidance (data : GlobalData) (degree cutoff B : ℕ)
    (hdegree : 1 ≤ degree) (hs : 2 ≤ degree) (hcutoff : degree ≤ cutoff)
    (hB : cutoff + 10 ≤ B)
    (hcard : Fintype.card (OriginalLabel (TypeILabel data degree hdegree) (Fin 1) cutoff) ≤ B)
    (P : ℝ[X]) (hP : P.natDegree ≤ degree) (hleading : 0 < P.coeff degree)
    (fixed : LocalFixed (globalLocalShape data degree 1 hdegree (Or.inl rfl)))
    (hretained : fixed.retained = {fixed.reference})
    (hindep : ∀ a, a ≠ fixed.reference.2.1 →
      ¬ MultiplicativelyDependent (data.bases.base a) (data.bases.base fixed.reference.2.1))
    {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ data.bases.base fixed.reference.2.1)
    {epsilon tau zeta : ℝ} (hepsilon : 0 < epsilon)
    (hepsSmall : epsilon ≤ 1 / 1000)
    (heps : epsilon ≤ testOmega degree (primeProportion (data.bases.base fixed.reference.2.1) p)
      (baseSeparation data.bases.base fixed.reference.2.1) ^ 4)
    (hheight : ∀ a, fixed.heightScale a = bottomExponent fixed.reference.2.1 degree
      (testRho degree (primeProportion (data.bases.base fixed.reference.2.1) p))
      (testAlpha degree (primeProportion (data.bases.base fixed.reference.2.1) p)) (1 / 10 : ℝ) a)
    (homega : rowOmega cutoff ≤ testOmega degree
      (primeProportion (data.bases.base fixed.reference.2.1) p)
      (baseSeparation data.bases.base fixed.reference.2.1))
    (hC : modulusConstant data.bases.count degree ≤ (weightC cutoff : ℝ))
    (htau : 0 < tau) (hzeta : 0 < zeta)
    (hsmall : zeta ≤ tau / (1000 * B * weightF cutoff B)) :
    ∀ᶠ Y : ℝ in atTop, ∀ grid : LocalGrid fixed epsilon (Y ^ zeta),
      (∀ a, grid.lowerHeight a =
        ceilingHeight (localBaseRadix fixed epsilon (Y ^ zeta) a) (Y ^ zeta) (fixed.heightScale a)) →
      grid.retainedHeight = selectedHeight (localRadix fixed epsilon (Y ^ zeta)) (Y ^ zeta)
        (testAlpha degree (primeProportion (data.bases.base fixed.reference.2.1) p)) (1 / 10 : ℝ) →
      let omega := testOmega degree (primeProportion (data.bases.base fixed.reference.2.1) p)
        (baseSeparation data.bases.base fixed.reference.2.1)
      let rho := testRho degree (primeProportion (data.bases.base fixed.reference.2.1) p)
      let R : ℕ := p ^ primeScaleHeight p (Y ^ zeta) rho
      let M := polynomialBottomModuli fixed epsilon (Y ^ zeta)
      ∀ L : ℕ, 1 ≤ L → grid.commonModulus = L * bottomLCM M →
        Nat.ModEq R (L * (bottomLCM M / M fixed.reference.2.1)) 1 →
        (∀ a, a ≠ fixed.reference.2.1 → M a ∣ grid.commonModulus / R) →
        (grid.commonModulus : ℝ) ≤ (Y ^ zeta) ^ modulusConstant data.bases.count degree →
      ∀ (H : ℕ) (positions : GlobalPosition data),
        (∀ a, Function.Injective (positions a)) →
        (∀ a j, (positions a j : ℝ) ≤ (Y ^ zeta) ^ (omega ^ 4)) →
      ∀ m : ℕ, 1 ≤ m →
        P.coeff degree * (m : ℝ) ^ degree ≤ (Y ^ zeta) ^
          (testAlpha degree (primeProportion (data.bases.base fixed.reference.2.1) p) / 1000) →
      ∀ (active : Finset (OriginalLabel (TypeILabel data degree hdegree) (Fin 1) cutoff))
        (representation : RowRepresentation (typeIRows data degree cutoff hdegree P positions m)
          (originalOrder cutoff) active),
        RepresentationControl representation cutoff Y ((Y ^ zeta) ^ (rowOmega cutoff ^ 4))
          (Y ^ (-40 * cutoff * tau)) →
      ∀ n : ℤ, Y / 2 ≤ (n : ℝ) → (n : ℝ) ≤ 3 * Y →
        RowNonresonance
          (fun v : active => (typeIRows data degree cutoff hdegree P positions m v).eval (n : ℝ))
          ((Y ^ zeta) ^ (weightF cutoff B : ℝ)) (Y ^ (-tau)) →
      ∀ i : lowerTestFamily H (localRadix fixed epsilon (Y ^ zeta))
          (fun label : TypeILabel data degree hdegree => grid.lowerHeight label.2.1) (LocalNear grid),
      ∀ z : ℤ, z ≠ 0 → |(z : ℝ)| ≤ (Y ^ zeta) ^ (10 * rowOmega cutoff) →
        LinearRowAvoidance
          (fun v : active => (typeIRows data degree cutoff hdegree P positions m v).eval (n : ℝ))
          (fun v : active => linearConstraintMultiplier cutoff representation.denominator (originalOrder cutoff v.val))
          ((Y ^ zeta) ^ (40 * (weightG cutoff B : ℝ)))
          ((z : ℝ) * selectedSlopeBeta degree (P.coeff degree)
            (fun label : TypeILabel data degree hdegree => (m : ℝ))
            (fun label : TypeILabel data degree hdegree => (positions label.2.1 label.2.2 : ℝ))
            (constraintDenominator cutoff representation.denominator) ((grid.commonModulus / R : ℕ) : ℝ)
            (typeIModulus data degree hdegree grid) fixed.reference grid.targetModulus i.val)
          (Y ^ (-(3 * tau / 2))) := by
  filter_upwards [eventually_typeI_phase_avoidance_uniform_of_scale_bound
    data degree cutoff B hdegree hs hcutoff hB hcard hleading fixed hretained hindep hp hpdvd
    hepsilon hepsSmall heps hheight homega hC htau hzeta hsmall] with Y havoid
  exact havoid P hP le_rfl

/-- Paper: b:glob-coefficient-uniformity, b:mb-scalechecks,
b:mb-slopeleading, b:mb-slopedifference. The Type-I avoidance conclusion is
uniform for a polynomial chosen after the scale, with its actual leading
coefficient between the fixed positive lower bound and the stated fourth-
power allowance, and with the original multiplier reserve. -/
theorem eventually_typeI_phase_avoidance_uniform (data : GlobalData) (degree cutoff B : ℕ)
    (hdegree : 1 ≤ degree) (hs : 2 ≤ degree) (hcutoff : degree ≤ cutoff)
    (hB : cutoff + 10 ≤ B)
    (hcard : Fintype.card (OriginalLabel (TypeILabel data degree hdegree) (Fin 1) cutoff) ≤ B)
    {leadingLower : ℝ} (hleadingLower : 0 < leadingLower)
    (fixed : LocalFixed (globalLocalShape data degree 1 hdegree (Or.inl rfl)))
    (hretained : fixed.retained = {fixed.reference})
    (hindep : ∀ a, a ≠ fixed.reference.2.1 →
      ¬ MultiplicativelyDependent (data.bases.base a) (data.bases.base fixed.reference.2.1))
    {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ data.bases.base fixed.reference.2.1)
    {epsilon tau zeta : ℝ} (hepsilon : 0 < epsilon)
    (hepsSmall : epsilon ≤ 1 / 1000)
    (heps : epsilon ≤ testOmega degree (primeProportion (data.bases.base fixed.reference.2.1) p)
      (baseSeparation data.bases.base fixed.reference.2.1) ^ 4)
    (hheight : ∀ a, fixed.heightScale a = bottomExponent fixed.reference.2.1 degree
      (testRho degree (primeProportion (data.bases.base fixed.reference.2.1) p))
      (testAlpha degree (primeProportion (data.bases.base fixed.reference.2.1) p)) (1 / 10 : ℝ) a)
    (homega : rowOmega cutoff ≤ testOmega degree
      (primeProportion (data.bases.base fixed.reference.2.1) p)
      (baseSeparation data.bases.base fixed.reference.2.1))
    (hC : modulusConstant data.bases.count degree ≤ (weightC cutoff : ℝ))
    (htau : 0 < tau) (hzeta : 0 < zeta)
    (hsmall : zeta ≤ tau / (1000 * B * weightF cutoff B)) :
    ∀ᶠ Y : ℝ in atTop, ∀ P : ℝ[X], P.natDegree = degree →
      leadingLower ≤ P.leadingCoeff →
      P.leadingCoeff ≤ (Y ^ zeta) ^ (testOmega degree
        (primeProportion (data.bases.base fixed.reference.2.1) p)
        (baseSeparation data.bases.base fixed.reference.2.1) ^ 4 / 100) →
      ∀ grid : LocalGrid fixed epsilon (Y ^ zeta),
      (∀ a, grid.lowerHeight a =
        ceilingHeight (localBaseRadix fixed epsilon (Y ^ zeta) a) (Y ^ zeta) (fixed.heightScale a)) →
      grid.retainedHeight = selectedHeight (localRadix fixed epsilon (Y ^ zeta)) (Y ^ zeta)
        (testAlpha degree (primeProportion (data.bases.base fixed.reference.2.1) p)) (1 / 10 : ℝ) →
      let omega := testOmega degree (primeProportion (data.bases.base fixed.reference.2.1) p)
        (baseSeparation data.bases.base fixed.reference.2.1)
      let rho := testRho degree (primeProportion (data.bases.base fixed.reference.2.1) p)
      let R : ℕ := p ^ primeScaleHeight p (Y ^ zeta) rho
      let M := polynomialBottomModuli fixed epsilon (Y ^ zeta)
      ∀ L : ℕ, 1 ≤ L → grid.commonModulus = L * bottomLCM M →
        Nat.ModEq R (L * (bottomLCM M / M fixed.reference.2.1)) 1 →
        (∀ a, a ≠ fixed.reference.2.1 → M a ∣ grid.commonModulus / R) →
        (grid.commonModulus : ℝ) ≤ (Y ^ zeta) ^ modulusConstant data.bases.count degree →
      ∀ (H : ℕ) (positions : GlobalPosition data),
        (∀ a, Function.Injective (positions a)) →
        (∀ a j, (positions a j : ℝ) ≤ (Y ^ zeta) ^ (omega ^ 4)) →
      ∀ m : ℕ, 1 ≤ m →
        (m : ℝ) ^ degree ≤ (Y ^ zeta) ^
          (testAlpha degree (primeProportion (data.bases.base fixed.reference.2.1) p) / 250000) →
      ∀ (active : Finset (OriginalLabel (TypeILabel data degree hdegree) (Fin 1) cutoff))
        (representation : RowRepresentation (typeIRows data degree cutoff hdegree P positions m)
          (originalOrder cutoff) active),
        RepresentationControl representation cutoff Y ((Y ^ zeta) ^ (rowOmega cutoff ^ 4))
          (Y ^ (-40 * cutoff * tau)) →
      ∀ n : ℤ, Y / 2 ≤ (n : ℝ) → (n : ℝ) ≤ 3 * Y →
        RowNonresonance
          (fun v : active => (typeIRows data degree cutoff hdegree P positions m v).eval (n : ℝ))
          ((Y ^ zeta) ^ (weightF cutoff B : ℝ)) (Y ^ (-tau)) →
      ∀ i : lowerTestFamily H (localRadix fixed epsilon (Y ^ zeta))
          (fun label : TypeILabel data degree hdegree => grid.lowerHeight label.2.1) (LocalNear grid),
      ∀ z : ℤ, z ≠ 0 → |(z : ℝ)| ≤ (Y ^ zeta) ^ (10 * rowOmega cutoff) →
        LinearRowAvoidance
          (fun v : active => (typeIRows data degree cutoff hdegree P positions m v).eval (n : ℝ))
          (fun v : active => linearConstraintMultiplier cutoff representation.denominator (originalOrder cutoff v.val))
          ((Y ^ zeta) ^ (40 * (weightG cutoff B : ℝ)))
          ((z : ℝ) * selectedSlopeBeta degree (P.coeff degree)
            (fun label : TypeILabel data degree hdegree => (m : ℝ))
            (fun label : TypeILabel data degree hdegree => (positions label.2.1 label.2.2 : ℝ))
            (constraintDenominator cutoff representation.denominator) ((grid.commonModulus / R : ℕ) : ℝ)
            (typeIModulus data degree hdegree grid) fixed.reference grid.targetModulus i.val)
          (Y ^ (-(3 * tau / 2))) := by
  have hlambda := primeProportion_pos (data.bases.base_ge_two fixed.reference.2.1) hp hpdvd
  have hlambda1 := (primeProportion_bounds (data.bases.base_ge_two fixed.reference.2.1) p).2
  have hsep := baseSeparation_pos data.bases.base data.bases.base_ge_two fixed.reference.2.1 hindep
  filter_upwards [(tendsto_rpow_atTop hzeta).eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_typeI_phase_avoidance_uniform_of_scale_bound
      data degree cutoff B hdegree hs hcutoff hB hcard hleadingLower fixed hretained hindep hp hpdvd
      hepsilon hepsSmall heps hheight homega hC htau hzeta hsmall] with Y hN havoid
  intro P hP hleadingBound hleadingHeight grid hlower htarget
  dsimp only
  intro L hL hcommon hmod hforeign hMsize H positions hinjective hpositions m hm hmheight
  have hcoeff : P.coeff degree = P.leadingCoeff := by rw [← hP]; rfl
  have hscale := typeI_leading_multiplier_scale_bound hs hlambda hlambda1 hsep hN
    (Nat.cast_nonneg m) hleadingHeight hmheight
  exact havoid P hP.le (by simpa only [hcoeff] using hleadingBound)
    grid hlower htarget L hL hcommon hmod hforeign hMsize H positions hinjective hpositions
    m hm (by simpa only [hcoeff] using hscale)

end
end GelfondSarnak.Transfer.PolynomialRows

end LeadingPhaseAvoidance
