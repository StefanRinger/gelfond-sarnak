module

public import GelfondSarnak.Transfer.PolynomialRows.Connection.OriginalTypeII
public import GelfondSarnak.Transfer.PolynomialRows.Multibase.SelectedCaseAvoidance

@[expose] public section

section TypeIIAvoidanceScope

/-! # The complete actual Type-II scalar-to-avoidance connection

One actual grid, one original pair and one row representation are used
throughout. The event is the same scalar event whose original law was
counted before the representation was selected. All algebraic and
geometric inputs of the three-case avoidance theorem are discharged.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace GelfondSarnak.Transfer.PolynomialRows.Connection
noncomputable section
open Classical Polynomial Filter Parameters TestGeometry Targets

set_option maxHeartbeats 600000 in
/-- The selected radix bounds are normalized before any original rows are introduced. -/
private theorem typeII_radix_bounds_aux {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N : ℝ)
    (hsize : (repeatedRadix (shape.base fixed.reference.2.1)
      (shape.base fixed.reference.2.1) N epsilon : ℝ) ≤ N ^ epsilon)
    (hlower : 4 ≤ repeatedRadix (shape.base fixed.reference.2.1)
      (shape.base fixed.reference.2.1) N epsilon) :
    (localRadix fixed epsilon N : ℝ) ≤ N ^ epsilon ∧ 2 ≤ localRadix fixed epsilon N := by
  constructor
  · rw [localRadix_eq_selected fixed epsilon N]
    simpa only [repeatedRadix_selected (shape.base_ge_two _)] using hsize
  · rw [localRadix_eq_selected fixed epsilon N]
    rw [repeatedRadix_selected (shape.base_ge_two _)] at hlower
    exact (by norm_num : (2 : ℕ) ≤ 4).trans hlower

/-- The original grid facts needed by the Type-II avoidance argument.
This proof-only record contains no polynomial, row representation or
selected test, so its geometric normalizations cannot unfold those data. -/
private structure TypeIIGridInputs {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)
    (R : ℕ) (omega rho alpha nu : ℝ) : Prop where
  scale_gt_one : 1 < N
  radix_lower : 2 ≤ localRadix fixed epsilon N
  radix_height : (localRadix fixed epsilon N : ℝ) ≤ N ^ (omega ^ 4)
  return_lower : 1 ≤ R
  return_height : (R : ℝ) ≤ N
  frequency_bound : (localRadix fixed epsilon N : ℝ) ^ 8 ≤ N ^ nu
  target_log : (99 / 1000 : ℝ) * Real.log N ≤ Real.log (grid.targetModulus : ℝ)
  target_size : |(gridScalarTargetResidue grid : ℝ) / R| ≤ N ^ (-(3 * alpha))
  residue_cases : ∀ a h, h ≤ grid.lowerHeight a →
    ((gridScalarResidue grid a h : ℝ) ≤ N ^ (rho / 2) →
      (gridScalarResidue grid a h : ℝ) / R ≤ N ^ (-3 * alpha)) ∧
    (N ^ (rho / 2) < (gridScalarResidue grid a h : ℝ) →
      ((R / Nat.gcd R (gridScalarResidue grid a h) : ℕ) : ℝ) *
        gridScalarTargetResidue grid / R ≤
          (localRadix fixed epsilon N : ℝ) * N ^ (-3 * alpha))
  near_small : ∀ (label : LocalLabel shape) (h : ℕ),
    h ≤ grid.lowerHeight label.2.1 → LocalNear grid label h →
      (gridScalarResidue grid label.2.1 h : ℝ) ≤ N ^ (rho / 2)
  integral_complements : ∃ c : Fin shape.baseCount → ℕ → ℤ,
    (∀ a h, h ≤ grid.lowerHeight a →
      ((grid.commonModulus / R : ℕ) : ℝ) / (localBaseRadix fixed epsilon N a : ℝ) ^ h =
        (c a h : ℝ) + (gridScalarResidue grid a h : ℝ) / R ∧
      |(c a h : ℝ)| ≤ grid.commonModulus) ∧
    ((grid.commonModulus / R : ℕ) : ℝ) / grid.targetModulus =
      (c fixed.reference.2.1 grid.retainedHeight : ℝ) +
        (gridScalarTargetResidue grid : ℝ) / R ∧
    |(c fixed.reference.2.1 grid.retainedHeight : ℝ)| ≤ grid.commonModulus

set_option maxHeartbeats 600000 in
/-- Paper: b:mb-residue, b:mb-targetrange, b:mb-nonzero.
The actual grid supplies all geometric inputs before the polynomial and
the original multiplier pair are introduced. The local shape stays
abstract throughout this proof. -/
private theorem eventually_typeII_grid_inputs_aux {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree)
    {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ shape.base fixed.reference.2.1)
    {epsilon separation beta : ℝ} (hepsilon : 0 < epsilon)
    (hsep : 0 < separation) (hbeta : (1 / 10 : ℝ) ≤ beta)
    (hepsSmall : epsilon ≤ 1 / 1000)
    (heps : epsilon ≤ testOmega shape.degree
      (primeProportion (shape.base fixed.reference.2.1) p) separation ^ 4)
    (hheight : ∀ a, fixed.heightScale a = bottomExponent fixed.reference.2.1 shape.degree
      (testRho shape.degree (primeProportion (shape.base fixed.reference.2.1) p))
      (testAlpha shape.degree (primeProportion (shape.base fixed.reference.2.1) p)) beta a) :
    ∀ᶠ N : ℝ in atTop, ∀ grid : LocalGrid fixed epsilon N,
      (∀ a, grid.lowerHeight a =
        ceilingHeight (localBaseRadix fixed epsilon N a) N (fixed.heightScale a)) →
      grid.retainedHeight = selectedHeight (localRadix fixed epsilon N) N
        (testAlpha shape.degree (primeProportion (shape.base fixed.reference.2.1) p)) beta →
      let R := p ^ primeScaleHeight p N
        (testRho shape.degree (primeProportion (shape.base fixed.reference.2.1) p))
      let M := polynomialBottomModuli fixed epsilon N
      ∀ L : ℕ, 1 ≤ L → grid.commonModulus = L * bottomLCM M →
        Nat.ModEq R (L * (bottomLCM M / M fixed.reference.2.1)) 1 →
        (∀ a, a ≠ fixed.reference.2.1 → M a ∣ grid.commonModulus / R) →
      TypeIIGridInputs grid R
        (testOmega shape.degree (primeProportion (shape.base fixed.reference.2.1) p) separation)
        (testRho shape.degree (primeProportion (shape.base fixed.reference.2.1) p))
        (testAlpha shape.degree (primeProportion (shape.base fixed.reference.2.1) p))
        (testNu shape.degree (primeProportion (shape.base fixed.reference.2.1) p) separation) := by
  have hlambda := primeProportion_pos (shape.base_ge_two fixed.reference.2.1) hp hpdvd
  have hlambda1 := (primeProportion_bounds (shape.base_ge_two fixed.reference.2.1) p).2
  have hstarHeight : fixed.heightScale fixed.reference.2.1 = beta +
      testAlpha shape.degree (primeProportion (shape.base fixed.reference.2.1) p) := by
    simpa only [bottomExponent, ite_true] using hheight fixed.reference.2.1
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    eventual_family_radix_bounds shape.base shape.base_ge_two fixed.reference.2.1 hepsilon,
    eventually_actual_grid_residue_cases fixed hs hp hpdvd hepsilon hsep
      ((by norm_num : (0 : ℝ) ≤ 1 / 10).trans hbeta) heps hstarHeight,
    eventually_actual_grid_integral_complements fixed hs hp hpdvd hepsilon hsep hbeta heps hheight]
    with N hN hradix hcases hcomplements
  intro grid hlower htarget
  dsimp only
  intro L hL hcommon hmod hforeign
  let R := p ^ primeScaleHeight p N
    (testRho shape.degree (primeProportion (shape.base fixed.reference.2.1) p))
  obtain ⟨hQsize, hQ⟩ := typeII_radix_bounds_aux fixed epsilon N
    (hradix fixed.reference.2.1).2.1 (hradix fixed.reference.2.1).2.2.1
  have hRheight : (R : ℝ) ≤ N := by
    have hh := polynomial_returnModulus_bound fixed hs hp hpdvd hN.le
    apply hh.trans
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hN.le (by norm_num : (19 / 25 : ℝ) ≤ 1)
  have hgeometry := hcases grid hlower htarget
  refine {
    scale_gt_one := hN
    radix_lower := hQ
    radix_height := hQsize.trans (Real.rpow_le_rpow_of_exponent_le hN.le heps)
    return_lower := pow_pos hp.pos _
    return_height := hRheight
    frequency_bound := actual_grid_eighth_frequency_bound hs hlambda hlambda1 hsep hN.le heps hQsize
    target_log := actual_grid_target_log_lower grid htarget hQ hN
      (testAlpha_bounds hs hlambda hlambda1).1.le hbeta hepsSmall hQsize
    target_size := ?_
    residue_cases := hgeometry.2.1
    near_small := hgeometry.2.2
    integral_complements := actual_grid_integral_complement_family grid R
      (hcomplements grid hlower L hL hcommon hmod hforeign) }
  rw [abs_of_nonneg (by positivity)]
  simpa only [neg_mul] using hgeometry.1

set_option maxHeartbeats 600000 in
/-- Actual integral complements and residue cases give every geometric test input. -/
private theorem typeII_geometry_inputs_aux (data : GlobalData) (degree : ℕ)
    (hdegree : 1 ≤ degree)
    {fixed : LocalFixed (globalLocalShape data degree 2 hdegree (Or.inr rfl))}
    {epsilon N omega rho alpha : ℝ} (grid : LocalGrid fixed epsilon N) (R H : ℕ)
    (positions : GlobalPosition data)
    (hpositions : ∀ a j, (positions a j : ℝ) ≤ N ^ (omega ^ 4))
    (c : Fin data.bases.count → ℕ → ℤ)
    (hc : ∀ a h, h ≤ grid.lowerHeight a →
      ((grid.commonModulus / R : ℕ) : ℝ) / (localBaseRadix fixed epsilon N a : ℝ) ^ h =
        (c a h : ℝ) + (gridScalarResidue grid a h : ℝ) / R ∧ |(c a h : ℝ)| ≤ grid.commonModulus)
    (hcases : ∀ a h, h ≤ grid.lowerHeight a →
      ((gridScalarResidue grid a h : ℝ) ≤ N ^ (rho / 2) →
        (gridScalarResidue grid a h : ℝ) / R ≤ N ^ (-3 * alpha)) ∧
      (N ^ (rho / 2) < (gridScalarResidue grid a h : ℝ) →
        ((R / Nat.gcd R (gridScalarResidue grid a h) : ℕ) : ℝ) * gridScalarTargetResidue grid / R ≤
          (localRadix fixed epsilon N : ℝ) * N ^ (-3 * alpha))) :
    ∀ j : lowerTestFamily H (localRadix fixed epsilon N)
      (fun label : TypeIILabel data degree hdegree => grid.lowerHeight label.2.1) (LocalNear grid),
      ((grid.commonModulus / R : ℕ) : ℝ) / typeIIModulus data degree hdegree grid j.val.label j.val.height =
          (c j.val.label.2.1 j.val.height : ℝ) + (gridScalarResidue grid j.val.label.2.1 j.val.height : ℝ) / R ∧
      gridScalarResidue grid j.val.label.2.1 j.val.height ≤ grid.commonModulus ∧
      |(c j.val.label.2.1 j.val.height : ℝ)| ≤ grid.commonModulus ∧
      |((typeIIPosition data degree hdegree positions j.val.label -
          typeIIPosition data degree hdegree positions fixed.reference : ℤ) : ℝ)| ≤ N ^ (omega ^ 4) ∧
      ((gridScalarResidue grid j.val.label.2.1 j.val.height : ℝ) ≤ N ^ (rho / 2) →
        |(gridScalarResidue grid j.val.label.2.1 j.val.height : ℝ) / R| ≤ N ^ (-(3 * alpha))) ∧
      (¬ (gridScalarResidue grid j.val.label.2.1 j.val.height : ℝ) ≤ N ^ (rho / 2) →
        |((R / Nat.gcd R (gridScalarResidue grid j.val.label.2.1 j.val.height) : ℕ) : ℝ) *
          gridScalarTargetResidue grid / R| ≤ (localRadix fixed epsilon N : ℝ) * N ^ (-(3 * alpha))) := by
  intro j
  have hj := (lowerTestFamily_original_cases
    (fun label : TypeIILabel data degree hdegree => grid.lowerHeight label.2.1) (LocalNear grid) j).2.1
  have hg := hcases j.val.label.2.1 j.val.height hj
  refine ⟨?_, gridScalarResidue_le_commonModulus grid _ _, (hc _ _ hj).2,
    typeIIPosition_sub_bound data degree hdegree positions hpositions j.val.label fixed.reference, ?_, ?_⟩
  · simpa only [typeIIModulus] using (hc _ _ hj).1
  · intro hsmallDelta
    rw [abs_of_nonneg (by positivity)]
    simpa only [neg_mul] using hg.1 hsmallDelta
  · intro hlargeDelta
    rw [abs_of_nonneg (by positivity)]
    simpa only [neg_mul] using hg.2 (lt_of_not_ge hlargeDelta)

set_option maxHeartbeats 1000000 in
/-- Paper: b:mb-slopeleading, b:mb-slopedifference, b:sp-scalar.
The actual original Type-II polynomial rows satisfy every lower-test
leading-phase avoidance condition outside their single original scalar
event and the diagonal. The same rounded grid and same selected
representation occur in every test. -/
theorem eventually_typeII_phase_avoidance (data : GlobalData) (degree cutoff B : ℕ)
    (hdegree : 1 ≤ degree) (hs : 2 ≤ degree) (hcutoff : degree ≤ cutoff)
    (hB : cutoff + 10 ≤ B)
    (hcard : Fintype.card (OriginalLabel (TypeIILabel data degree hdegree) (Fin 2) cutoff) ≤ B)
    (fixed : LocalFixed (globalLocalShape data degree 2 hdegree (Or.inr rfl)))
    (hretained : fixed.retained = {fixed.reference})
    (hindep : ∀ a, a ≠ fixed.reference.2.1 →
      ¬ MultiplicativelyDependent (data.bases.base a) (data.bases.base fixed.reference.2.1))
    {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ data.bases.base fixed.reference.2.1)
    {epsilon beta tau zeta : ℝ} (hepsilon : 0 < epsilon)
    (hbeta : (1 / 10 : ℝ) ≤ beta) (hepsSmall : epsilon ≤ 1 / 1000)
    (heps : epsilon ≤ testOmega degree (primeProportion (data.bases.base fixed.reference.2.1) p)
      (baseSeparation data.bases.base fixed.reference.2.1) ^ 4)
    (hheight : ∀ a, fixed.heightScale a = bottomExponent fixed.reference.2.1 degree
      (testRho degree (primeProportion (data.bases.base fixed.reference.2.1) p))
      (testAlpha degree (primeProportion (data.bases.base fixed.reference.2.1) p)) beta a)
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
        (testAlpha degree (primeProportion (data.bases.base fixed.reference.2.1) p)) beta →
      let omega := testOmega degree (primeProportion (data.bases.base fixed.reference.2.1) p)
        (baseSeparation data.bases.base fixed.reference.2.1)
      let rho := testRho degree (primeProportion (data.bases.base fixed.reference.2.1) p)
      let R := p ^ primeScaleHeight p (Y ^ zeta) rho
      let M := polynomialBottomModuli fixed epsilon (Y ^ zeta)
      ∀ L : ℕ, 1 ≤ L → grid.commonModulus = L * bottomLCM M →
        Nat.ModEq R (L * (bottomLCM M / M fixed.reference.2.1)) 1 →
        (∀ a, a ≠ fixed.reference.2.1 → M a ∣ grid.commonModulus / R) →
        (grid.commonModulus : ℝ) ≤ (Y ^ zeta) ^ modulusConstant data.bases.count degree →
      ∀ (H : ℕ) (positions : GlobalPosition data),
        (∀ a, Function.Injective (positions a)) →
        (∀ a j, (positions a j : ℝ) ≤ (Y ^ zeta) ^ (omega ^ 4)) →
      ∀ P : ℝ[X], P.natDegree ≤ degree →
      ∀ first second : ℕ, first ≠ second →
        ¬ typeIIScalarBad data degree hdegree positions grid H R omega rho
          (P.coeff degree) (first : ℝ) (second : ℝ) →
      ∀ (active : Finset (OriginalLabel (TypeIILabel data degree hdegree) (Fin 2) cutoff))
        (representation : RowRepresentation (typeIIRows data degree cutoff hdegree P positions first second)
          (originalOrder cutoff) active),
        RepresentationControl representation cutoff Y ((Y ^ zeta) ^ (rowOmega cutoff ^ 4))
          (Y ^ (-40 * cutoff * tau)) →
      ∀ n : ℤ, Y / 2 ≤ (n : ℝ) → (n : ℝ) ≤ 3 * Y →
        RowNonresonance
          (fun v : active => (typeIIRows data degree cutoff hdegree P positions first second v).eval (n : ℝ))
          ((Y ^ zeta) ^ (weightF cutoff B : ℝ)) (Y ^ (-tau)) →
      ∀ i : lowerTestFamily H (localRadix fixed epsilon (Y ^ zeta))
          (fun label : TypeIILabel data degree hdegree => grid.lowerHeight label.2.1) (LocalNear grid),
      ∀ z : ℤ, z ≠ 0 → |(z : ℝ)| ≤ (Y ^ zeta) ^ (10 * rowOmega cutoff) →
        LinearRowAvoidance
          (fun v : active => (typeIIRows data degree cutoff hdegree P positions first second v).eval (n : ℝ))
          (fun v : active => linearConstraintMultiplier cutoff representation.denominator (originalOrder cutoff v.val))
          ((Y ^ zeta) ^ (40 * (weightG cutoff B : ℝ)))
          ((z : ℝ) * selectedSlopeBeta degree (P.coeff degree)
            (fun label : TypeIILabel data degree hdegree => (twoGroupMultiplier first second label.1 : ℝ))
            (fun label : TypeIILabel data degree hdegree => (positions label.2.1 label.2.2 : ℝ))
            (constraintDenominator cutoff representation.denominator) ((grid.commonModulus / R : ℕ) : ℝ)
            (typeIIModulus data degree hdegree grid) fixed.reference grid.targetModulus i.val)
          (Y ^ (-(3 * tau / 2))) := by
  have hr : 1 ≤ cutoff := hdegree.trans hcutoff
  have hlambda := primeProportion_pos (data.bases.base_ge_two fixed.reference.2.1) hp hpdvd
  have hlambda1 := (primeProportion_bounds (data.bases.base_ge_two fixed.reference.2.1) p).2
  have hsep := baseSeparation_pos data.bases.base data.bases.base_ge_two fixed.reference.2.1 hindep
  have hnu := testNu_bounds hs hlambda hsep
  filter_upwards [(tendsto_rpow_atTop hzeta).eventually
      (eventually_typeII_grid_inputs_aux fixed hs hp hpdvd
        hepsilon hsep hbeta hepsSmall heps hheight),
    eventually_all_selected_phase_avoidance
      (κ := OriginalLabel (TypeIILabel data degree hdegree) (Fin 2) cutoff)
      (Label := TypeIILabel data degree hdegree) degree cutoff data.bases.count B hs hr hB hcard
      hlambda hlambda1 hsep homega hC htau hzeta hsmall]
    with Y hgridInputs havoid
  intro grid hlower htarget
  dsimp only
  intro L hL hcommon hmod hforeign hMsize
  have geometry := hgridInputs grid hlower htarget L hL hcommon hmod hforeign
  obtain ⟨c, hc, hcstar, hcstarBound⟩ := geometry.integral_complements
  let omega := testOmega degree (primeProportion (data.bases.base fixed.reference.2.1) p)
    (baseSeparation data.bases.base fixed.reference.2.1)
  let rho := testRho degree (primeProportion (data.bases.base fixed.reference.2.1) p)
  let R := p ^ primeScaleHeight p (Y ^ zeta) rho
  have hN : 1 < Y ^ zeta := geometry.scale_gt_one
  intro H positions hinjective hpositions P hP first second hdiag hgood
    active representation control n hnLow hnHigh hnonres i z hz0 hz
  have hscalars (j : lowerTestFamily H (localRadix fixed epsilon (Y ^ zeta))
      (fun label : TypeIILabel data degree hdegree => grid.lowerHeight label.2.1) (LocalNear grid))
      (w : ℤ) (hw0 : w ≠ 0) (hw : |(w : ℝ)| ≤ (Y ^ zeta) ^ (10 * omega)) :
      (Y ^ zeta) ^ (-2 : ℝ) ≤ circleNorm (representation.originalRationalScalar cutoff R
        (selectedScalarCoefficients degree
          (fun label : TypeIILabel data degree hdegree => (twoGroupMultiplier first second label.1 : ℝ))
          (typeIIPosition data degree hdegree positions)
          (typeIIModulus data degree hdegree grid) fixed.reference grid.targetModulus (Y ^ zeta) rho
          (fun label => originalDerivativeLabel cutoff label degree hs hcutoff)
          (Sum.inr fixed.reference.1) R (gridScalarTargetResidue grid)
          (fun label : TypeIILabel data degree hdegree => gridScalarResidue grid label.2.1) j.val w) n) :=
    typeII_actual_scalar_good data degree cutoff hdegree hs hcutoff positions hinjective P hP
      grid hretained geometry.radix_lower R geometry.return_lower hindep hN
      hnu.1.le hnu.2.2.1 geometry.frequency_bound geometry.target_log
      geometry.near_small homega H first second hdiag hgood active representation control.height n j w hw0 hw
  have hrowEvals : ∀ label : TypeIILabel data degree hdegree,
      (typeIIRows data degree cutoff hdegree P positions first second
        (originalDerivativeLabel cutoff label degree hs hcutoff)).eval (n : ℝ) =
          P.coeff degree * (twoGroupMultiplier first second label.1 : ℝ) ^ degree :=
    fun label => typeIIRows_leading_eval data degree cutoff hdegree hs hcutoff
      P hP positions first second label (n : ℝ)
  have hdifferenceEval :
      (typeIIRows data degree cutoff hdegree P positions first second
        (Sum.inr fixed.reference.1)).eval (n : ℝ) =
          P.coeff degree * (twoGroupMultiplier first second fixed.reference.1 : ℝ) ^ (degree - 1) :=
    typeIIRows_difference_eval data degree cutoff hdegree P positions first second fixed.reference.1 (n : ℝ)
  have hgeometryInput := typeII_geometry_inputs_aux data degree hdegree grid R H positions
    hpositions c hc geometry.residue_cases
  have hzFull : |(z : ℝ)| ≤ (Y ^ zeta) ^ (10 * omega) :=
    hz.trans (Real.rpow_le_rpow_of_exponent_le hN.le
      (mul_le_mul_of_nonneg_left homega (by norm_num : (0 : ℝ) ≤ 10)))
  have result := havoid (typeIIRows data degree cutoff hdegree P positions first second)
    (originalOrder cutoff) active representation control H (localRadix fixed epsilon (Y ^ zeta))
    grid.commonModulus R (gridScalarTargetResidue grid)
    ((by decide : 1 ≤ 2).trans geometry.radix_lower) geometry.return_lower
    geometry.return_height geometry.radix_height hMsize
    (fun label : TypeIILabel data degree hdegree => grid.lowerHeight label.2.1) (LocalNear grid)
    (fun label : TypeIILabel data degree hdegree => (twoGroupMultiplier first second label.1 : ℝ))
    (typeIIPosition data degree hdegree positions) (typeIIModulus data degree hdegree grid)
    fixed.reference grid.targetModulus (P.coeff degree) ((grid.commonModulus / R : ℕ) : ℝ)
    (fun label => originalDerivativeLabel cutoff label degree hs hcutoff) (Sum.inr fixed.reference.1)
    (fun label : TypeIILabel data degree hdegree => gridScalarResidue grid label.2.1)
    (fun label h => c label.2.1 h) (c fixed.reference.2.1 grid.retainedHeight) n hnLow hnHigh
    hrowEvals hdifferenceEval hcstar hcstarBound geometry.target_size hgeometryInput
    hnonres hscalars i z hz0 hzFull
  have hpositionCast :
      (fun label : TypeIILabel data degree hdegree =>
        ((typeIIPosition data degree hdegree positions label : ℤ) : ℝ)) =
      (fun label : TypeIILabel data degree hdegree =>
        (positions label.2.1 label.2.2 : ℝ)) := by
    funext label
    simp only [typeIIPosition, Int.cast_natCast]
  rw [hpositionCast] at result
  exact result

end
end GelfondSarnak.Transfer.PolynomialRows.Connection

end TypeIIAvoidanceScope
