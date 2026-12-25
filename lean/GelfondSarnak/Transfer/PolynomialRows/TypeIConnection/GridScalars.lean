module

public import GelfondSarnak.Transfer.PolynomialRows.TypeIConnection.Nonvanishing
public import GelfondSarnak.Transfer.PolynomialRows.Connection.ActualGrid
public import GelfondSarnak.Transfer.PolynomialGridChoice

@[expose] public section

/-! # Selected Type-I scalars on the actual rounded grid -/

section RoundedGridScalars

/-! All Type-I scalar tests hold on the actual rounded polynomial grid.
The original one-group labels, natural positions, return modulus and
selected row representation are preserved simultaneously. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters TestGeometry Targets Connection

set_option maxHeartbeats 800000 in
/-- Paper: b:glob-coefficient-uniformity, b:mb-residue,
b:mb-slopeleading, b:mb-slopedifference. The actual rounded Type-I grid gives
all scalar tests uniformly after only a positive leading lower bound is fixed. -/
theorem eventually_global_typeI_selected_scalar_separation_uniform {κ : Type*} [Fintype κ]
    (data : GlobalData) (degree : ℕ) (hdegree : 1 ≤ degree) (hs : 2 ≤ degree)
    (fixed : LocalFixed (globalLocalShape data degree 1 hdegree (Or.inl rfl)))
    (hretained : fixed.retained = {fixed.reference})
    {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ data.bases.base fixed.reference.2.1)
    (hindep : ∀ a, a ≠ fixed.reference.2.1 →
      ¬ MultiplicativelyDependent (data.bases.base a) (data.bases.base fixed.reference.2.1))
    {epsilon leadingLower : ℝ} (hepsilon : 0 < epsilon) (heps : epsilon ≤ 1 / 1000)
    (hepsomega : epsilon ≤ testOmega degree
      (primeProportion (data.bases.base fixed.reference.2.1) p)
      (baseSeparation data.bases.base fixed.reference.2.1) ^ 4)
    (hheight : fixed.heightScale fixed.reference.2.1 = (1 / 10 : ℝ) +
      testAlpha degree (primeProportion (data.bases.base fixed.reference.2.1) p))
    (hleadingLower : 0 < leadingLower) :
    let lambda := primeProportion (data.bases.base fixed.reference.2.1) p
    let separation := baseSeparation data.bases.base fixed.reference.2.1
    ∀ᶠ N : ℝ in atTop, ∀ leading : ℝ, leadingLower ≤ leading →
      ∀ (grid : LocalGrid fixed epsilon N),
      (∀ a, grid.lowerHeight a =
        ceilingHeight (localBaseRadix fixed epsilon N a) N (fixed.heightScale a)) →
      grid.retainedHeight = selectedHeight (localRadix fixed epsilon N) N
        (testAlpha degree lambda) (1 / 10 : ℝ) →
      ∀ (positions : GlobalPosition data), (∀ a, Function.Injective (positions a)) →
      (∀ a j, (positions a j : ℝ) ≤ N ^ (testOmega degree lambda separation ^ 4)) →
      ∀ (rows : κ → ℝ[X]) (order : κ → ℕ) (active : Finset κ)
        (representation : RowRepresentation rows order active) (auxiliaryDegree : ℕ),
      (constraintDenominator auxiliaryDegree representation.denominator : ℝ) ≤
        N ^ (testOmega degree lambda separation ^ 3) →
      ∀ (multiplier : LocalLabel (globalLocalShape data degree 1 hdegree (Or.inl rfl)) → ℝ)
        (m : ℝ), 1 ≤ m → leading * m ^ degree ≤ N ^ (testAlpha degree lambda / 1000) →
      (∀ label, multiplier label = m) →
      ∀ (rowLabel : LocalLabel (globalLocalShape data degree 1 hdegree (Or.inl rfl)) → κ)
        (differenceRow : κ) (n : ℤ),
      (∀ label, (rows (rowLabel label)).eval (n : ℝ) = leading * m ^ degree) →
      (rows differenceRow).eval (n : ℝ) = leading * m ^ (degree - 1) →
      ∀ (H : ℕ) (i : lowerTestFamily H (localRadix fixed epsilon N)
        (fun label : LocalLabel (globalLocalShape data degree 1 hdegree (Or.inl rfl)) => grid.lowerHeight label.2.1)
        (LocalNear grid)) (z : ℤ), z ≠ 0 →
      |(z : ℝ)| ≤ N ^ (10 * testOmega degree lambda separation) →
      N ^ (-2 : ℝ) ≤ circleNorm (representation.originalRationalScalar auxiliaryDegree
        (p ^ primeScaleHeight p N (testRho degree lambda))
        (selectedScalarCoefficients degree multiplier
          (fun label => (positions label.2.1 label.2.2 : ℤ))
          (fun label height => (localBaseRadix fixed epsilon N label.2.1 : ℝ) ^ height)
          fixed.reference grid.targetModulus N (testRho degree lambda) rowLabel differenceRow
          (p ^ primeScaleHeight p N (testRho degree lambda)) (gridScalarTargetResidue grid)
          (fun label => gridScalarResidue grid label.2.1) i.val z) n) := by
  intro lambda separation
  have hlambda : 0 < lambda := primeProportion_pos (data.bases.base_ge_two _) hp hpdvd
  have hlambda1 : lambda ≤ 1 := (primeProportion_bounds (data.bases.base_ge_two _) p).2
  have hsep : 0 < separation := baseSeparation_pos data.bases.base data.bases.base_ge_two
    fixed.reference.2.1 hindep
  have halpha : 0 < testAlpha degree lambda := (testAlpha_bounds hs hlambda hlambda1).1
  have hnu := testNu_bounds hs hlambda hsep
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    eventual_family_radix_bounds data.bases.base data.bases.base_ge_two fixed.reference.2.1 hepsilon,
    eventually_actual_grid_residue_cases fixed hs hp hpdvd hepsilon hsep
      (by norm_num : (0 : ℝ) ≤ 1 / 10) hepsomega hheight,
    eventually_typeI_selected_scalar_separation_uniform (κ := κ)
      (Label := LocalLabel (globalLocalShape data degree 1 hdegree (Or.inl rfl)))
      hs hlambda hlambda1 hsep hleadingLower] with N hN hradix hgeometry hscalar
  intro leading hleadingBound grid hlower htarget positions hinjective hposition rows order active representation
    auxiliaryDegree hclearing multiplier m hm hmheight hmultiplier rowLabel differenceRow n hrows
    hdifference H i z hz hzheight
  let R : ℕ := p ^ primeScaleHeight p N (testRho degree lambda)
  have hR : 1 ≤ R := Nat.one_le_pow _ _ hp.pos
  have hRheight : (R : ℝ) ≤ N ^ (19 / 25 : ℝ) :=
    polynomial_returnModulus_bound fixed hs hp hpdvd hN.le
  have hQ : 2 ≤ localRadix fixed epsilon N := by
    rw [localRadix_eq_selected fixed epsilon N]
    have h := (hradix fixed.reference.2.1).2.2.1
    rw [repeatedRadix_selected (data.bases.base_ge_two _)] at h
    exact (by norm_num : (2 : ℕ) ≤ 4).trans h
  have hQsize : (localRadix fixed epsilon N : ℝ) ≤ N ^ epsilon := by
    rw [localRadix_eq_selected fixed epsilon N]
    have h := (hradix fixed.reference.2.1).2.1
    simpa only [globalLocalShape, repeatedRadix_selected (data.bases.base_ge_two _)] using h
  have hQomega : (localRadix fixed epsilon N : ℝ) ≤ N ^ (testOmega degree lambda separation ^ 4) :=
    hQsize.trans (Real.rpow_le_rpow_of_exponent_le hN.le hepsomega)
  have hfrequency : (localRadix fixed epsilon N : ℝ) ^ 8 ≤
      N ^ testNu degree lambda separation :=
    actual_grid_eighth_frequency_bound hs hlambda hlambda1 hsep hN.le hepsomega hQsize
  have htargetlog : (99 / 1000 : ℝ) * Real.log N ≤ Real.log (grid.targetModulus : ℝ) :=
    actual_grid_target_log_lower grid htarget hQ hN halpha.le
      (by norm_num : (1 / 10 : ℝ) ≤ 1 / 10) heps hQsize
  have hgeom := hgeometry grid hlower htarget
  have hnearSmall : ∀ (label : LocalLabel (globalLocalShape data degree 1 hdegree (Or.inl rfl)))
      (height : ℕ), height ≤ grid.lowerHeight label.2.1 → LocalNear grid label height →
      (gridScalarResidue grid label.2.1 height : ℝ) ≤ N ^ (testRho degree lambda / 2) := by
    simpa only [globalLocalShape, lambda] using hgeom.2.2
  have hnonzero := globalTypeIScalarNumerator_ne_zero data degree hdegree hs positions hinjective
    grid hretained hQ R hR (testRho degree lambda) hindep hN hnu.1.le hnu.2.2.1
    hfrequency htargetlog hnearSmall H i z hz
  have hi := lowerTestFamily_original_cases
    (fun label : LocalLabel (globalLocalShape data degree 1 hdegree (Or.inl rfl)) => grid.lowerHeight label.2.1)
    (LocalNear grid) i
  have hposdiff : |(((positions i.val.label.2.1 i.val.label.2.2 : ℤ) -
      (positions fixed.reference.2.1 fixed.reference.2.2 : ℤ) : ℤ) : ℝ)| ≤
        N ^ (testOmega degree lambda separation ^ 4) := by
    push_cast
    have hlabelNonnegative : (0 : ℝ) ≤ (positions i.val.label.2.1 i.val.label.2.2 : ℝ) :=
      Nat.cast_nonneg _
    have hreferenceNonnegative : (0 : ℝ) ≤
        (positions fixed.reference.2.1 fixed.reference.2.2 : ℝ) := Nat.cast_nonneg _
    exact abs_le.mpr ⟨by linarith only [hposition fixed.reference.2.1 fixed.reference.2.2,
      hlabelNonnegative],
      by linarith only [hposition i.val.label.2.1 i.val.label.2.2,
        hreferenceNonnegative]⟩
  have htargetSize : |(gridScalarTargetResidue grid : ℝ) / R| ≤
      N ^ (-(3 * testAlpha degree lambda)) := by
    rw [abs_of_nonneg (by positivity)]
    simpa only [globalLocalShape, R, lambda, neg_mul] using hgeom.1
  have hsmallSize
      (hsmall : (gridScalarResidue grid i.val.label.2.1 i.val.height : ℝ) ≤
        N ^ (testRho degree lambda / 2)) :
      |(gridScalarResidue grid i.val.label.2.1 i.val.height : ℝ) / R| ≤
        N ^ (-(3 * testAlpha degree lambda)) := by
    rw [abs_of_nonneg (by positivity)]
    simpa only [globalLocalShape, R, lambda, neg_mul] using
      (hgeom.2.1 i.val.label.2.1 i.val.height hi.2.1).1 hsmall
  have hlargeSize
      (hlarge : ¬ (gridScalarResidue grid i.val.label.2.1 i.val.height : ℝ) ≤
        N ^ (testRho degree lambda / 2)) :
      |((R / Nat.gcd R (gridScalarResidue grid i.val.label.2.1 i.val.height) : ℕ) : ℝ) *
        gridScalarTargetResidue grid / R| ≤
        (localRadix fixed epsilon N : ℝ) * N ^ (-(3 * testAlpha degree lambda)) := by
    rw [abs_of_nonneg (by positivity)]
    simpa only [globalLocalShape, R, lambda, neg_mul] using
      (hgeom.2.1 i.val.label.2.1 i.val.height hi.2.1).2 (lt_of_not_ge hlarge)
  exact hscalar leading hleadingBound rows order active representation auxiliaryDegree H (localRadix fixed epsilon N)
    R (gridScalarTargetResidue grid) ((by norm_num : (1 : ℕ) ≤ 2).trans hQ)
    hQomega hR hRheight hclearing
    (fun label => grid.lowerHeight label.2.1) (LocalNear grid) multiplier
    (fun label => (positions label.2.1 label.2.2 : ℤ)) fixed.reference
    (fun label height => (localBaseRadix fixed epsilon N label.2.1 : ℝ) ^ height)
    grid.targetModulus (testRho degree lambda) m rowLabel differenceRow
    (fun label => gridScalarResidue grid label.2.1) n hm hmheight hmultiplier hrows hdifference
    htargetSize i z hz hzheight hposdiff hsmallSize hlargeSize hnonzero

/-- Paper: b:mb-scalechecks, b:mb-residue, b:mb-slopeleading, b:mb-slopedifference, b:sp-scalar. On the literal Type-I polynomial grid,
every selected scalar test holds for every original multiplier in its
allowed range. The actual residue bounds and integer nonvanishing are
proved here from the grid and the original injective position maps. -/
theorem eventually_global_typeI_selected_scalar_separation {κ : Type*} [Fintype κ]
    (data : GlobalData) (degree : ℕ) (hdegree : 1 ≤ degree) (hs : 2 ≤ degree)
    (fixed : LocalFixed (globalLocalShape data degree 1 hdegree (Or.inl rfl)))
    (hretained : fixed.retained = {fixed.reference})
    {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ data.bases.base fixed.reference.2.1)
    (hindep : ∀ a, a ≠ fixed.reference.2.1 →
      ¬ MultiplicativelyDependent (data.bases.base a) (data.bases.base fixed.reference.2.1))
    {epsilon leading : ℝ} (hepsilon : 0 < epsilon) (heps : epsilon ≤ 1 / 1000)
    (hepsomega : epsilon ≤ testOmega degree
      (primeProportion (data.bases.base fixed.reference.2.1) p)
      (baseSeparation data.bases.base fixed.reference.2.1) ^ 4)
    (hheight : fixed.heightScale fixed.reference.2.1 = (1 / 10 : ℝ) +
      testAlpha degree (primeProportion (data.bases.base fixed.reference.2.1) p))
    (hleading : 0 < leading) :
    let lambda := primeProportion (data.bases.base fixed.reference.2.1) p
    let separation := baseSeparation data.bases.base fixed.reference.2.1
    ∀ᶠ N : ℝ in atTop,
      ∀ (grid : LocalGrid fixed epsilon N),
      (∀ a, grid.lowerHeight a =
        ceilingHeight (localBaseRadix fixed epsilon N a) N (fixed.heightScale a)) →
      grid.retainedHeight = selectedHeight (localRadix fixed epsilon N) N
        (testAlpha degree lambda) (1 / 10 : ℝ) →
      ∀ (positions : GlobalPosition data), (∀ a, Function.Injective (positions a)) →
      (∀ a j, (positions a j : ℝ) ≤ N ^ (testOmega degree lambda separation ^ 4)) →
      ∀ (rows : κ → ℝ[X]) (order : κ → ℕ) (active : Finset κ)
        (representation : RowRepresentation rows order active) (auxiliaryDegree : ℕ),
      (constraintDenominator auxiliaryDegree representation.denominator : ℝ) ≤
        N ^ (testOmega degree lambda separation ^ 3) →
      ∀ (multiplier : LocalLabel (globalLocalShape data degree 1 hdegree (Or.inl rfl)) → ℝ)
        (m : ℝ), 1 ≤ m → leading * m ^ degree ≤ N ^ (testAlpha degree lambda / 1000) →
      (∀ label, multiplier label = m) →
      ∀ (rowLabel : LocalLabel (globalLocalShape data degree 1 hdegree (Or.inl rfl)) → κ)
        (differenceRow : κ) (n : ℤ),
      (∀ label, (rows (rowLabel label)).eval (n : ℝ) = leading * m ^ degree) →
      (rows differenceRow).eval (n : ℝ) = leading * m ^ (degree - 1) →
      ∀ (H : ℕ) (i : lowerTestFamily H (localRadix fixed epsilon N)
        (fun label : LocalLabel (globalLocalShape data degree 1 hdegree (Or.inl rfl)) => grid.lowerHeight label.2.1)
        (LocalNear grid)) (z : ℤ), z ≠ 0 →
      |(z : ℝ)| ≤ N ^ (10 * testOmega degree lambda separation) →
      N ^ (-2 : ℝ) ≤ circleNorm (representation.originalRationalScalar auxiliaryDegree
        (p ^ primeScaleHeight p N (testRho degree lambda))
        (selectedScalarCoefficients degree multiplier
          (fun label => (positions label.2.1 label.2.2 : ℤ))
          (fun label height => (localBaseRadix fixed epsilon N label.2.1 : ℝ) ^ height)
          fixed.reference grid.targetModulus N (testRho degree lambda) rowLabel differenceRow
          (p ^ primeScaleHeight p N (testRho degree lambda)) (gridScalarTargetResidue grid)
          (fun label => gridScalarResidue grid label.2.1) i.val z) n) := by
  dsimp only
  filter_upwards [eventually_global_typeI_selected_scalar_separation_uniform (κ := κ)
    data degree hdegree hs fixed hretained hp hpdvd hindep hepsilon heps hepsomega hheight hleading]
    with N hscalar
  exact hscalar leading le_rfl

end
end GelfondSarnak.Transfer.PolynomialRows

end RoundedGridScalars
