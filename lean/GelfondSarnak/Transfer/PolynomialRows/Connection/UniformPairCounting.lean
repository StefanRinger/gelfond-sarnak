module

public import GelfondSarnak.Transfer.PolynomialRows.Connection.OriginalPairExceptions
public import GelfondSarnak.Transfer.PolynomialRows.Connection.UniformScalarCounting
public import GelfondSarnak.Transfer.PolynomialRows.Connection.UniformUpperCounting

@[expose] public section

section UniformPairCountingScope

/-! # The uniform original Type-II exceptional population

The event and constant are exactly the fixed-input event and constant.
The threshold now precedes the varying leading coefficient as well as
all original multiplier pairs, grids, positions and representations.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace GelfondSarnak.Transfer.PolynomialRows.Connection
noncomputable section
open Classical Polynomial Filter Parameters TestGeometry Targets

/-- Paper: b:glob-coefficient-uniformity, b:sp-scalar. On the literal polynomial grid, the one
original scalar event has its power-density bound under the actual
dyadic multiplier readers, uniformly before the row data are selected. -/
theorem eventually_uniform_typeII_scalar_bad_bound (data : GlobalData) (degree : ℕ)
    (hdegree : 1 ≤ degree) (hs : 2 ≤ degree)
    (fixed : LocalFixed (globalLocalShape data degree 2 hdegree (Or.inr rfl)))
    (hindep : ∀ a, a ≠ fixed.reference.2.1 →
      ¬ MultiplicativelyDependent (data.bases.base a) (data.bases.base fixed.reference.2.1))
    {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ data.bases.base fixed.reference.2.1)
    {epsilon beta leadingLower : ℝ} (hepsilon : 0 < epsilon) (hbeta : 0 ≤ beta)
    (heps : epsilon ≤ testOmega degree (primeProportion (data.bases.base fixed.reference.2.1) p)
      (baseSeparation data.bases.base fixed.reference.2.1) ^ 4)
    (hheight : fixed.heightScale fixed.reference.2.1 = beta +
      testAlpha degree (primeProportion (data.bases.base fixed.reference.2.1) p))
    (hleadingLower : 0 < leadingLower) :
    ∀ᶠ N : ℝ in atTop, ∀ leading : ℝ, leadingLower ≤ leading →
      leading ≤ N ^ (testOmega degree (primeProportion (data.bases.base fixed.reference.2.1) p)
        (baseSeparation data.bases.base fixed.reference.2.1) ^ 4 / 100) →
      ∀ grid : LocalGrid fixed epsilon N,
      (∀ a, grid.lowerHeight a =
        ceilingHeight (localBaseRadix fixed epsilon N a) N (fixed.heightScale a)) →
      grid.retainedHeight = selectedHeight (localRadix fixed epsilon N) N
        (testAlpha degree (primeProportion (data.bases.base fixed.reference.2.1) p)) beta →
      let omega := testOmega degree (primeProportion (data.bases.base fixed.reference.2.1) p)
        (baseSeparation data.bases.base fixed.reference.2.1)
      let rho := testRho degree (primeProportion (data.bases.base fixed.reference.2.1) p)
      let R := p ^ primeScaleHeight p N rho
      ∀ (H : ℕ) (positions : GlobalPosition data),
        (∀ a j, (positions a j : ℝ) ≤ N ^ (omega ^ 4)) →
      ∀ (M : ℕ) (hM : 0 < M), N ^ (5000 * modulusConstant data.bases.count degree) ≤ (M : ℝ) →
      ∀ outer : FiniteLaw (Fin M),
        letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
        (outer.prod (FiniteLaw.uniform (Fin M))).real
          (fun pair => if typeIIScalarBad data degree hdegree positions grid H R omega rho leading
            ((M + pair.1.val : ℕ) : ℝ) ((M + pair.2.val : ℕ) : ℝ) then 1 else 0) ≤
          252 * (Fintype.card (TypeIILabel data degree hdegree) : ℝ) * H * N ^ (-(30 * omega)) := by
  have hlambda := primeProportion_pos (data.bases.base_ge_two fixed.reference.2.1) hp hpdvd
  have hlambda1 := (primeProportion_bounds (data.bases.base_ge_two fixed.reference.2.1) p).2
  have hsep := baseSeparation_pos data.bases.base data.bases.base_ge_two fixed.reference.2.1 hindep
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    eventual_family_radix_bounds data.bases.base data.bases.base_ge_two fixed.reference.2.1 hepsilon,
    eventually_actual_grid_residue_cases fixed hs hp hpdvd hepsilon hsep hbeta heps hheight,
    eventually_uniform_staticScalar_bad_bound hs data.bases.count hlambda hlambda1 hsep hleadingLower]
    with N hN hradix hcases hcount
  intro leading hleadingLow hleadingHigh grid hlower htarget
  dsimp only
  intro H positions hpositions M hM hlength outer
  letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let omega := testOmega degree (primeProportion (data.bases.base fixed.reference.2.1) p)
    (baseSeparation data.bases.base fixed.reference.2.1)
  let rho := testRho degree (primeProportion (data.bases.base fixed.reference.2.1) p)
  let R := p ^ primeScaleHeight p N rho
  have hQsize : (localRadix fixed epsilon N : ℝ) ≤ N ^ epsilon := by
    rw [localRadix_eq_selected fixed epsilon N]
    simpa only [globalLocalShape, repeatedRadix_selected (data.bases.base_ge_two _)] using
      (hradix fixed.reference.2.1).2.1
  have hQ : 1 ≤ localRadix fixed epsilon N := by
    rw [localRadix_eq_selected fixed epsilon N]
    have hh := (hradix fixed.reference.2.1).2.2.1
    rw [repeatedRadix_selected (data.bases.base_ge_two _)] at hh
    exact (by norm_num : (1 : ℕ) ≤ 4).trans hh
  have hQheight : (localRadix fixed epsilon N : ℝ) ≤ N ^ (omega ^ 4) :=
    hQsize.trans (Real.rpow_le_rpow_of_exponent_le hN.le heps)
  have hR : 1 ≤ R := pow_pos hp.pos _
  have hRheight : (R : ℝ) ≤ N ^ (19 / 25 : ℝ) :=
    polynomial_returnModulus_bound fixed hs hp hpdvd hN.le
  have hgeometry := hcases grid hlower htarget
  have htargetSize : |(gridScalarTargetResidue grid : ℝ) / R| ≤
      N ^ (-(3 * testAlpha degree (primeProportion (data.bases.base fixed.reference.2.1) p))) := by
    rw [abs_of_nonneg (by positivity)]
    simpa only [globalLocalShape, R, rho, neg_mul] using hgeometry.1
  have htestGeometry (i : lowerTestFamily H (localRadix fixed epsilon N)
      (fun label : TypeIILabel data degree hdegree => grid.lowerHeight label.2.1) (LocalNear grid)) :
      |((typeIIPosition data degree hdegree positions i.val.label -
        typeIIPosition data degree hdegree positions fixed.reference : ℤ) : ℝ)| ≤ N ^ (omega ^ 4) ∧
      ((gridScalarResidue grid i.val.label.2.1 i.val.height : ℝ) ≤ N ^ (rho / 2) →
        |(gridScalarResidue grid i.val.label.2.1 i.val.height : ℝ) / R| ≤
          N ^ (-(3 * testAlpha degree (primeProportion (data.bases.base fixed.reference.2.1) p)))) ∧
      (¬ (gridScalarResidue grid i.val.label.2.1 i.val.height : ℝ) ≤ N ^ (rho / 2) →
        |((R / Nat.gcd R (gridScalarResidue grid i.val.label.2.1 i.val.height) : ℕ) : ℝ) *
          gridScalarTargetResidue grid / R| ≤ (localRadix fixed epsilon N : ℝ) *
            N ^ (-(3 * testAlpha degree (primeProportion (data.bases.base fixed.reference.2.1) p)))) := by
    have hh := (lowerTestFamily_original_cases
      (fun label : TypeIILabel data degree hdegree => grid.lowerHeight label.2.1) (LocalNear grid) i).2.1
    have hg := hgeometry.2.1 i.val.label.2.1 i.val.height hh
    refine ⟨typeIIPosition_sub_bound data degree hdegree positions hpositions i.val.label fixed.reference, ?_, ?_⟩
    · intro hsmall
      rw [abs_of_nonneg (by positivity)]
      simpa only [globalLocalShape, R, rho, neg_mul] using hg.1 hsmall
    · intro hlarge
      rw [abs_of_nonneg (by positivity)]
      simpa only [globalLocalShape, R, rho, neg_mul] using hg.2 (lt_of_not_ge hlarge)
  have result := hcount leading hleadingLow hleadingHigh (Fin M) (TypeIILabel data degree hdegree) H (localRadix fixed epsilon N)
    R (gridScalarTargetResidue grid) hQ hQheight hR hRheight
    (fun label : TypeIILabel data degree hdegree => grid.lowerHeight label.2.1) (LocalNear grid)
    (typeIISameGroup data degree hdegree) (typeIIPosition data degree hdegree positions) fixed.reference
    (typeIIModulus data degree hdegree grid) grid.targetModulus rho
    (fun label : TypeIILabel data degree hdegree => gridScalarResidue grid label.2.1)
    htargetSize htestGeometry M hM (M : ℤ) hlength outer
    (fun i : Fin M => ((M + i.val : ℕ) : ℝ))
  simpa only [typeIIScalarBad, Int.cast_add, Int.cast_natCast, Nat.cast_add] using result

/-- Paper: b:glob-coefficient-uniformity, b:mb-upper, b:sp-scalar, b:sp-II. One threshold controls
the unchanged original union of the upper-root failure, scalar failure
and diagonal, before the multiplier length, positions, first law or
original row data are chosen. -/
theorem eventually_uniform_typeII_pair_bad_bound (data : GlobalData) (degree : ℕ)
    (hdegree : 1 ≤ degree) (hs : 2 ≤ degree)
    (fixed : LocalFixed (globalLocalShape data degree 2 hdegree (Or.inr rfl)))
    (hindep : ∀ a, a ≠ fixed.reference.2.1 →
      ¬ MultiplicativelyDependent (data.bases.base a) (data.bases.base fixed.reference.2.1))
    {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ data.bases.base fixed.reference.2.1)
    {epsilon leadingLower : ℝ} (hepsilon : 0 < epsilon) (hepsSmall : epsilon ≤ 1 / 1000)
    (heps : epsilon ≤ testOmega degree (primeProportion (data.bases.base fixed.reference.2.1) p)
      (baseSeparation data.bases.base fixed.reference.2.1) ^ 4)
    (hheight : fixed.heightScale fixed.reference.2.1 = degreeConstant degree +
      testAlpha degree (primeProportion (data.bases.base fixed.reference.2.1) p))
    (hleadingLower : 0 < leadingLower) :
    ∀ᶠ N : ℝ in atTop, ∀ leading : ℝ, leadingLower ≤ leading →
      leading ≤ N ^ (testOmega degree (primeProportion (data.bases.base fixed.reference.2.1) p)
        (baseSeparation data.bases.base fixed.reference.2.1) ^ 4 / 100) →
      ∀ grid : LocalGrid fixed epsilon N,
      (∀ a, grid.lowerHeight a =
        ceilingHeight (localBaseRadix fixed epsilon N a) N (fixed.heightScale a)) →
      grid.retainedHeight = selectedHeight (localRadix fixed epsilon N) N
        (testAlpha degree (primeProportion (data.bases.base fixed.reference.2.1) p)) (degreeConstant degree) →
      ∀ positions : GlobalPosition data,
        (∀ a j, (positions a j : ℝ) ≤ N ^
          (testOmega degree (primeProportion (data.bases.base fixed.reference.2.1) p)
            (baseSeparation data.bases.base fixed.reference.2.1) ^ 4)) →
      ∀ (M : ℕ) (hM : 0 < M), N ^ (5000 * modulusConstant data.bases.count degree) ≤ (M : ℝ) →
      ∀ outer : FiniteLaw (Fin M),
        letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
        (outer.prod (FiniteLaw.uniform (Fin M))).real
          (fun pair => if typeIIPairBad data degree hdegree positions grid p leading
            (M + pair.1.val) (M + pair.2.val) then 1 else 0) ≤
          typeIIPairBadConstant data degree hdegree epsilon fixed.windowLength *
            N ^ (-(30 * testOmega degree (primeProportion (data.bases.base fixed.reference.2.1) p)
              (baseSeparation data.bases.base fixed.reference.2.1))) := by
  have hlambda := primeProportion_pos (data.bases.base_ge_two fixed.reference.2.1) hp hpdvd
  have hlambda1 := (primeProportion_bounds (data.bases.base_ge_two fixed.reference.2.1) p).2
  have hsep := baseSeparation_pos data.bases.base data.bases.base_ge_two fixed.reference.2.1 hindep
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_uniform_typeII_scalar_bad_bound data degree hdegree hs fixed hindep hp hpdvd hepsilon
      (degreeConstant_pos hs).le heps hheight hleadingLower,
    eventually_uniform_typeII_original_upper_bad_bound data degree hdegree hs fixed hindep hp hpdvd
      hepsilon hepsSmall heps hleadingLower] with N hN hscalar hupper
  intro leading hleadingLow hleadingHigh grid hlower htarget positions hpositions M hM hlength outer
  letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let omega := testOmega degree (primeProportion (data.bases.base fixed.reference.2.1) p)
    (baseSeparation data.bases.base fixed.reference.2.1)
  let nu := testNu degree (primeProportion (data.bases.base fixed.reference.2.1) p)
    (baseSeparation data.bases.base fixed.reference.2.1)
  let rho := testRho degree (primeProportion (data.bases.base fixed.reference.2.1) p)
  let R := p ^ primeScaleHeight p N rho
  let H := retainedHeightCap epsilon fixed.windowLength
  let scalar : Fin M × Fin M → Prop := fun pair =>
    typeIIScalarBad data degree hdegree positions grid H R omega rho leading
      ((M + pair.1.val : ℕ) : ℝ) ((M + pair.2.val : ℕ) : ℝ)
  let upper : Fin M × Fin M → Prop := fun pair => upperFailure
    (paperUpperSystem data.bases.base
      (actualRadixExponents data.bases.base fixed.reference.2.1 N epsilon)
      fixed.reference.2.1 degree p N leading) H (N ^ nu) (N ^ (-(1 / 2 : ℝ)))
      ((M + pair.1.val : ℕ) : ℝ) ((M + pair.2.val : ℕ) : ℝ)
  let law := outer.prod (FiniteLaw.uniform (Fin M))
  have hscalarCount := hscalar leading hleadingLow hleadingHigh grid hlower htarget H positions hpositions M hM hlength outer
  have hdiagonalScalar := typeII_diagonal_scalar_union data degree hdegree hs positions grid H R hM outer
    hN hlambda hlambda1 hsep hlength hscalarCount
  have hupperCount := hupper leading hleadingLow hleadingHigh M hM hlength outer
  have hpower : N ^ (-3 * nu) ≤ N ^ (-(30 * omega)) := by
    apply Real.rpow_le_rpow_of_exponent_le hN
    have hh := thirty_testOmega_le_three_testNu hs hlambda hsep
    change 30 * omega ≤ 3 * nu at hh
    linarith
  have hupperWeak : law.real (fun pair => if upper pair then 1 else 0) ≤
      126 * (data.bases.count : ℝ) * (H + 1 : ℕ) * N ^ (-(30 * omega)) :=
    hupperCount.trans (mul_le_mul_of_nonneg_left hpower (by positivity))
  have hpoint (pair : Fin M × Fin M) :
      (if typeIIPairBad data degree hdegree positions grid p leading
        (M + pair.1.val) (M + pair.2.val) then (1 : ℝ) else 0) ≤
      (if M + pair.1.val = M + pair.2.val ∨ scalar pair then (1 : ℝ) else 0) +
      (if upper pair then 1 else 0) := by
    have hbad : typeIIPairBad data degree hdegree positions grid p leading
        (M + pair.1.val) (M + pair.2.val) ↔
        (M + pair.1.val = M + pair.2.val ∨ scalar pair) ∨ upper pair := by
      change (M + pair.1.val = M + pair.2.val ∨ scalar pair ∨ upper pair) ↔ _
      exact or_assoc.symm
    rw [hbad]
    by_cases hleft : M + pair.1.val = M + pair.2.val ∨ scalar pair <;>
      by_cases hright : upper pair <;>
      simp only [hleft, hright, or_false, or_true, ite_true, ite_false] <;> norm_num
  calc
    _ ≤ law.real (fun pair =>
        (if M + pair.1.val = M + pair.2.val ∨ scalar pair then (1 : ℝ) else 0) +
        (if upper pair then 1 else 0)) := law.real_mono hpoint
    _ = law.real (fun pair => if M + pair.1.val = M + pair.2.val ∨ scalar pair then 1 else 0) +
        law.real (fun pair => if upper pair then 1 else 0) := law.real_add _ _
    _ ≤ (252 * (Fintype.card (TypeIILabel data degree hdegree) : ℝ) * H + 1) *
        N ^ (-(30 * omega)) + 126 * (data.bases.count : ℝ) * (H + 1 : ℕ) *
        N ^ (-(30 * omega)) := add_le_add hdiagonalScalar hupperWeak
    _ = _ := by unfold typeIIPairBadConstant; dsimp only [H, omega]; ring


end
end GelfondSarnak.Transfer.PolynomialRows.Connection

end UniformPairCountingScope
