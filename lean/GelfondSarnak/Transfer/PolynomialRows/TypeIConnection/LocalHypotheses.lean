module

public import GelfondSarnak.Transfer.PolynomialRows.TypeIConnection.Arithmetic
public import GelfondSarnak.Transfer.PolynomialPairHypotheses
public import GelfondSarnak.Transfer.PolynomialRootTests
public import GelfondSarnak.Transfer.PolynomialGridReturn
public import GelfondSarnak.Transfer.PolynomialFixedSelection

@[expose] public section

/-! # The original Type-I pairs satisfy all four local hypotheses

The original polynomial, multiplier, positions, active rows, representation
and constraint weight are unchanged. The literal root tests and every
lower-phase avoidance test are discharged before the common pair theorem
is applied. All outer centers retain their original unconditioned mass.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters TestGeometry Targets Drawing

/-- Paper: b:glob-coefficient-uniformity, b:mb-upper,
b:mb-slopeleading, b:mb-slopedifference, b:sp-avoid, b:sp-lowform,
b:sp-marg, b:sp-mix, b:sp-inner. The complete original Type-I local hypotheses
have a common threshold before the polynomial and all its coefficients.
Only a fixed positive leading lower bound and the literal combined scale
enter the common arithmetic and root-test kernels. -/
theorem eventually_typeI_original_local_hypotheses_uniform_of_scale_bound
    (data : GlobalData) (degree cutoff B : ℕ)
    (hdegree : 1 ≤ degree) (hs : 2 ≤ degree) (hcutoff : degree ≤ cutoff)
    (hB : cutoff + 10 ≤ B)
    (hcount : ∑ a : OriginalLabel (TypeILabel data degree hdegree) (Fin 1) cutoff,
      originalOrder cutoff a ≤ B)
    {leadingLower : ℝ} (hleadingLower : 0 < leadingLower)
    (fixed : LocalFixed (globalLocalShape data degree 1 hdegree (Or.inl rfl)))
    (hretained : fixed.retained = {fixed.reference})
    (hmassBound : 2 ≤ fixed.massBound) (hcap : fixed.testPower ≤ (1 / 1000 : ℝ))
    (hbadBound : 576 * (Fintype.card (TypeILabel data degree hdegree) : ℝ) *
      retainedHeightCap (localEpsilon fixed) fixed.windowLength ≤ fixed.badBound)
    (hindep : ∀ a, a ≠ fixed.reference.2.1 →
      ¬ MultiplicativelyDependent (data.bases.base a) (data.bases.base fixed.reference.2.1))
    {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ data.bases.base fixed.reference.2.1)
    (hepsilonSmall : localEpsilon fixed ≤ 1 / 1000)
    (hepsilonRows : localEpsilon fixed ≤ rowOmega cutoff ^ 4)
    (hepsilonOmega : localEpsilon fixed ≤ testOmega degree
      (primeProportion (data.bases.base fixed.reference.2.1) p)
      (baseSeparation data.bases.base fixed.reference.2.1) ^ 4)
    (hnu : fixed.testPower ≤ testNu degree
      (primeProportion (data.bases.base fixed.reference.2.1) p)
      (baseSeparation data.bases.base fixed.reference.2.1))
    (hheight : ∀ a, fixed.heightScale a = bottomExponent fixed.reference.2.1 degree
      (testRho degree (primeProportion (data.bases.base fixed.reference.2.1) p))
      (testAlpha degree (primeProportion (data.bases.base fixed.reference.2.1) p)) (1 / 10 : ℝ) a)
    (homega : rowOmega cutoff ≤ testOmega degree
      (primeProportion (data.bases.base fixed.reference.2.1) p)
      (baseSeparation data.bases.base fixed.reference.2.1))
    (hC : modulusConstant data.bases.count degree ≤ (weightC cutoff : ℝ))
    {tau zeta : ℝ} (htau : 0 < tau) (hzeta : 0 < zeta)
    (hsmall : zeta ≤ tau / (1000 * B * weightF cutoff B)) :
    ∀ᶠ Y : ℝ in atTop, ∀ hYpositive : 0 < Y,
      ∀ (P : ℝ[X]) (hP : P.natDegree = degree), leadingLower ≤ P.coeff degree →
      ∀ grid : LocalGrid fixed (localEpsilon fixed) (Y ^ zeta),
      (∀ a, grid.lowerHeight a = ceilingHeight
        (localBaseRadix fixed (localEpsilon fixed) (Y ^ zeta) a) (Y ^ zeta) (fixed.heightScale a)) →
      grid.retainedHeight = selectedHeight (localRadix fixed (localEpsilon fixed) (Y ^ zeta))
        (Y ^ zeta) (testAlpha degree (primeProportion (data.bases.base fixed.reference.2.1) p))
        (1 / 10 : ℝ) →
      let omega := testOmega degree (primeProportion (data.bases.base fixed.reference.2.1) p)
        (baseSeparation data.bases.base fixed.reference.2.1)
      let R : ℕ := p ^ primeScaleHeight p (Y ^ zeta)
        (testRho degree (primeProportion (data.bases.base fixed.reference.2.1) p))
      let M := polynomialBottomModuli fixed (localEpsilon fixed) (Y ^ zeta)
      ∀ commonMultiplier : ℕ, 1 ≤ commonMultiplier →
        grid.commonModulus = commonMultiplier * bottomLCM M →
        Nat.ModEq R (commonMultiplier * (bottomLCM M / M fixed.reference.2.1)) 1 →
        (∀ a, a ≠ fixed.reference.2.1 → M a ∣ grid.commonModulus / R) →
        (grid.commonModulus : ℝ) ≤ (Y ^ zeta) ^ modulusConstant data.bases.count degree →
      ∀ positions : GlobalPosition data,
        (∀ a, Function.Injective (positions a)) →
        (∀ a j, (positions a j : ℝ) ≤ (Y ^ zeta) ^ (omega ^ 4)) →
      ∀ (m : ℕ) (hm : 1 ≤ m),
        P.coeff degree * (m : ℝ) ^ degree ≤ (Y ^ zeta) ^
          (testAlpha degree (primeProportion (data.bases.base fixed.reference.2.1) p) / 1000) →
      ∀ (twist : ℝ[X]) (htwist : twist.natDegree ≤ data.twistDegree),
      ∀ (active : Finset (OriginalLabel (TypeILabel data degree hdegree) (Fin 1) cutoff))
        (representation : RowRepresentation (typeIRows data degree cutoff hdegree P positions m)
          (originalOrder cutoff) active),
        RepresentationControl representation cutoff Y ((Y ^ zeta) ^ (rowOmega cutoff ^ 4))
          (Y ^ (-40 * cutoff * tau)) →
      ∀ (K : ℕ) (center : Fin K → ℤ) (bad : Finset ℕ), (K : ℝ) ≤ Y + 1 →
        (∀ n : Fin K, n.val ∉ bad → Y / 2 ≤ (center n : ℝ) ∧ (center n : ℝ) ≤ 3 * Y) →
      let order : active → ℕ := fun a => originalOrder cutoff a.val
      let value := fun (n : Fin K) (a : active) =>
        (typeIRows data degree cutoff hdegree P positions m a.val).eval (center n : ℝ)
      (∀ n : Fin K, n.val ∉ bad → RowNonresonance (value n)
        ((Y ^ zeta) ^ (weightF cutoff B : ℝ)) (Y ^ (-tau))) →
      let D : ℕ := grid.commonModulus / R
      ∃ (hD : 1 ≤ D) (hMD : grid.commonModulus ∣ D ^ 2),
        let U := ⌊Y ^ (2 * tau)⌋₊
        let b := constraintDenominator cutoff representation.denominator
        let coordinates := constraintCoordinates order cutoff representation.denominator D grid.commonModulus
          representation.denominator_pos hD grid.commonModulus_pos
          (fun a => (originalOrder_bounds (by omega : 2 ≤ cutoff) a.val).2) hMD
        let radius := constraintRadius order cutoff (Y ^ zeta)
        let weight := fun (n : Fin K) (u : Fin U) =>
          coordinates.weight radius (value n) (fun _ => 0) ((1 : ℤ) + u.val)
        let datum := polynomialPairDatum (globalLocalShape data degree 1 hdegree (Or.inl rfl)) P hP
          (fun _ : Fin 1 => (m : ℝ)) (fun _ => by exact_mod_cast (show m ≠ 0 from Nat.ne_of_gt hm))
          (fun label : TypeILabel data degree hdegree => (positions label.2.1 label.2.2 : ℝ))
          center b D R (Nat.one_le_pow _ _ representation.denominator_pos) hD
          (by exact pow_pos hp.pos _) twist htwist
        ∃ hweight : ∀ n u, 0 ≤ weight n u,
          LocalHypotheses grid
            (originalPairData (originalIntervalMass Y bad)
              (originalIntervalMass_nonneg hYpositive.le bad) weight hweight datum) := by
  have hr : 2 ≤ cutoff := hs.trans hcutoff
  have hcard := (originalLabel_card_le_order_sum hr).trans hcount
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop hzeta).eventually (eventually_gt_atTop (1 : ℝ)),
    (tendsto_rpow_atTop hzeta).eventually
      (eventual_family_radix_bounds data.bases.base data.bases.base_ge_two fixed.reference.2.1
        (localEpsilon_pos fixed)),
    (tendsto_rpow_atTop hzeta).eventually
      (eventually_polynomial_lowerHeight_cap fixed (localEpsilon_pos fixed)),
    (tendsto_rpow_atTop hzeta).eventually
      (eventually_polynomialGrid_return_factorization fixed hs hindep hp hpdvd
        (localEpsilon_pos fixed) hepsilonOmega (by norm_num : (1 / 10 : ℝ) ≤ 1 / 10) hheight),
    (tendsto_rpow_atTop hzeta).eventually
      (eventually_polynomial_typeI_roots fixed hs hindep hp hpdvd hleadingLower
        (localEpsilon_pos fixed) hepsilonSmall hnu),
    eventually_typeI_phase_avoidance_uniform_of_scale_bound
      data degree cutoff B hdegree hs hcutoff hB hcard hleadingLower
      fixed hretained hindep hp hpdvd (localEpsilon_pos fixed) hepsilonSmall hepsilonOmega
      hheight homega hC htau hzeta hsmall,
    eventually_polynomial_pair_hypotheses fixed hs cutoff B hcutoff hB hcount hretained
      hmassBound hcap htau hzeta hsmall]
    with Y hY hN hradix hheightCap hreturn hroots havoid hpair
  intro hYpositive P hP hleadingBound grid hlower htarget
  subst degree
  let degree := P.natDegree
  have hP : P.natDegree = degree := rfl
  have hleading : 0 < P.coeff degree := hleadingLower.trans_le hleadingBound
  have hcoeff : P.coeff degree = P.leadingCoeff := rfl
  dsimp only
  intro commonMultiplier hcommonMultiplier hcommon hmod hforeign hMsize positions hinjective
    hpositions m hm hmheight twist htwist active representation control K center bad hK hcenter
  intro hnonres
  let R : ℕ := p ^ primeScaleHeight p (Y ^ zeta)
    (testRho degree (primeProportion (data.bases.base fixed.reference.2.1) p))
  let D : ℕ := grid.commonModulus / R
  let H := retainedHeightCap (localEpsilon fixed) fixed.windowLength
  have hreturn' := hreturn grid hlower
  have hR : 1 ≤ R := hreturn'.2.2.1
  have hD : 1 ≤ D := hreturn'.2.2.2.1
  have hMR : grid.commonModulus = D * R := hreturn'.2.2.2.2.1
  have hMD : grid.commonModulus ∣ D ^ 2 := hreturn'.2.2.2.2.2.2.1
  have hDle : D ≤ grid.commonModulus := hreturn'.2.2.2.2.2.2.2
  refine ⟨hD, hMD, ?_⟩
  have hDheight : (D : ℝ) ≤ (Y ^ zeta) ^ ((weightC cutoff : ℝ) + 1) := by
    calc
      _ ≤ (grid.commonModulus : ℝ) := by exact_mod_cast hDle
      _ ≤ (Y ^ zeta) ^ modulusConstant data.bases.count degree := hMsize
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN.le (by linarith [hC])
  have hRheight : (R : ℝ) ≤ (Y ^ zeta) ^ (19 / 25 : ℝ) :=
    polynomial_returnModulus_bound fixed hs hp hpdvd hN.le
  have hQ : 2 ≤ localRadix fixed (localEpsilon fixed) (Y ^ zeta) := by
    rw [localRadix_eq_selected fixed (localEpsilon fixed) (Y ^ zeta)]
    have hh := (hradix fixed.reference.2.1).2.2.1
    rw [repeatedRadix_selected (data.bases.base_ge_two _)] at hh
    exact (by norm_num : (2 : ℕ) ≤ 4).trans hh
  have hQsize : (localRadix fixed (localEpsilon fixed) (Y ^ zeta) : ℝ) ≤
      (Y ^ zeta) ^ localEpsilon fixed := by
    rw [localRadix_eq_selected fixed (localEpsilon fixed) (Y ^ zeta)]
    have hh := (hradix fixed.reference.2.1).2.1
    simpa only [globalLocalShape, repeatedRadix_selected (data.bases.base_ge_two _)] using hh
  have hQheight : (localRadix fixed (localEpsilon fixed) (Y ^ zeta) : ℝ) ≤
      (Y ^ zeta) ^ (rowOmega cutoff ^ 4) :=
    hQsize.trans (Real.rpow_le_rpow_of_exponent_le hN.le hepsilonRows)
  have hmultiplier : ∀ _ : Fin 1, (m : ℝ) ≠ 0 := by
    intro _
    exact_mod_cast (show m ≠ 0 from Nat.ne_of_gt hm)
  have htargetModulus : grid.targetModulus = selectedTargetModulus
      (data.bases.base fixed.reference.2.1)
      (actualRadixExponents data.bases.base fixed.reference.2.1 (Y ^ zeta)
        (localEpsilon fixed) fixed.reference.2.1) (Y ^ zeta)
      (testAlpha degree (primeProportion (data.bases.base fixed.reference.2.1) p)) (1 / 10 : ℝ) := by
    rw [LocalGrid.targetModulus, htarget,
      ← polynomialGrid_selected_radix fixed (localEpsilon fixed) (Y ^ zeta), polynomialGrid_radix]
    rfl
  have hpair' := hpair hYpositive P hP (fun _ : Fin 1 => (m : ℝ)) hmultiplier
    (fun label : TypeILabel data degree hdegree => (positions label.2.1 label.2.2 : ℝ)) twist htwist
  apply hpair' active representation control D grid.commonModulus R hD grid.commonModulus_pos hR
    hMD hMR hDheight hRheight grid H rfl hQ hQheight (hheightCap grid hlower) hbadBound
    K center bad hK hcenter hnonres
  · intro n u hn hu
    apply hroots grid (fun a => by simpa only [globalLocalShape, hheight] using hlower a) htargetModulus
      _ (P.coeff degree * (m : ℝ) ^ degree) ?_ rfl ?_ hmheight
    · intro group
      change P.leadingCoeff * (m : ℝ) ^ degree = P.coeff degree * (m : ℝ) ^ degree
      rw [hcoeff]
    · exact hleadingBound.trans
        (le_mul_of_one_le_right hleading.le (one_le_pow₀ (by exact_mod_cast hm)))
  · intro n hn i z hz0 hz
    have hcenter' := hcenter n hn
    have havoidance := havoid P hP.le hleadingBound grid hlower htarget
      commonMultiplier hcommonMultiplier hcommon hmod hforeign hMsize
      H positions hinjective hpositions m hm hmheight active representation control
      (center n) hcenter'.1 hcenter'.2 (hnonres n hn) i z hz0 hz
    convert havoidance using 1 <;> rfl

/-- Paper: b:mb-upper, b:mb-slopeleading, b:mb-slopedifference, b:sp-avoid, b:sp-lowform, b:sp-marg,
b:sp-mix, b:sp-inner. The actual original Type-I pairs satisfy the full local hypotheses with their
original interval mass and actual positive-draw constraint weight. The exact quotient and its
divisibility are derived from the rounded grid, using the same active row representation in every
test. -/
theorem eventually_typeI_original_local_hypotheses
    (data : GlobalData) (degree cutoff B : ℕ)
    (hdegree : 1 ≤ degree) (hs : 2 ≤ degree) (hcutoff : degree ≤ cutoff)
    (hB : cutoff + 10 ≤ B)
    (hcount : ∑ a : OriginalLabel (TypeILabel data degree hdegree) (Fin 1) cutoff,
      originalOrder cutoff a ≤ B)
    (P : ℝ[X]) (hP : P.natDegree = degree) (hleading : 0 < P.coeff degree)
    (fixed : LocalFixed (globalLocalShape data degree 1 hdegree (Or.inl rfl)))
    (hretained : fixed.retained = {fixed.reference})
    (hmassBound : 2 ≤ fixed.massBound) (hcap : fixed.testPower ≤ (1 / 1000 : ℝ))
    (hbadBound : 576 * (Fintype.card (TypeILabel data degree hdegree) : ℝ) *
      retainedHeightCap (localEpsilon fixed) fixed.windowLength ≤ fixed.badBound)
    (hindep : ∀ a, a ≠ fixed.reference.2.1 →
      ¬ MultiplicativelyDependent (data.bases.base a) (data.bases.base fixed.reference.2.1))
    {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ data.bases.base fixed.reference.2.1)
    (hepsilonSmall : localEpsilon fixed ≤ 1 / 1000)
    (hepsilonRows : localEpsilon fixed ≤ rowOmega cutoff ^ 4)
    (hepsilonOmega : localEpsilon fixed ≤ testOmega degree
      (primeProportion (data.bases.base fixed.reference.2.1) p)
      (baseSeparation data.bases.base fixed.reference.2.1) ^ 4)
    (hnu : fixed.testPower ≤ testNu degree
      (primeProportion (data.bases.base fixed.reference.2.1) p)
      (baseSeparation data.bases.base fixed.reference.2.1))
    (hheight : ∀ a, fixed.heightScale a = bottomExponent fixed.reference.2.1 degree
      (testRho degree (primeProportion (data.bases.base fixed.reference.2.1) p))
      (testAlpha degree (primeProportion (data.bases.base fixed.reference.2.1) p)) (1 / 10 : ℝ) a)
    (homega : rowOmega cutoff ≤ testOmega degree
      (primeProportion (data.bases.base fixed.reference.2.1) p)
      (baseSeparation data.bases.base fixed.reference.2.1))
    (hC : modulusConstant data.bases.count degree ≤ (weightC cutoff : ℝ))
    {tau zeta : ℝ} (htau : 0 < tau) (hzeta : 0 < zeta)
    (hsmall : zeta ≤ tau / (1000 * B * weightF cutoff B)) :
    ∀ᶠ Y : ℝ in atTop, ∀ hYpositive : 0 < Y,
      ∀ grid : LocalGrid fixed (localEpsilon fixed) (Y ^ zeta),
      (∀ a, grid.lowerHeight a = ceilingHeight
        (localBaseRadix fixed (localEpsilon fixed) (Y ^ zeta) a) (Y ^ zeta) (fixed.heightScale a)) →
      grid.retainedHeight = selectedHeight (localRadix fixed (localEpsilon fixed) (Y ^ zeta))
        (Y ^ zeta) (testAlpha degree (primeProportion (data.bases.base fixed.reference.2.1) p))
        (1 / 10 : ℝ) →
      let omega := testOmega degree (primeProportion (data.bases.base fixed.reference.2.1) p)
        (baseSeparation data.bases.base fixed.reference.2.1)
      let R : ℕ := p ^ primeScaleHeight p (Y ^ zeta)
        (testRho degree (primeProportion (data.bases.base fixed.reference.2.1) p))
      let M := polynomialBottomModuli fixed (localEpsilon fixed) (Y ^ zeta)
      ∀ commonMultiplier : ℕ, 1 ≤ commonMultiplier →
        grid.commonModulus = commonMultiplier * bottomLCM M →
        Nat.ModEq R (commonMultiplier * (bottomLCM M / M fixed.reference.2.1)) 1 →
        (∀ a, a ≠ fixed.reference.2.1 → M a ∣ grid.commonModulus / R) →
        (grid.commonModulus : ℝ) ≤ (Y ^ zeta) ^ modulusConstant data.bases.count degree →
      ∀ positions : GlobalPosition data,
        (∀ a, Function.Injective (positions a)) →
        (∀ a j, (positions a j : ℝ) ≤ (Y ^ zeta) ^ (omega ^ 4)) →
      ∀ (m : ℕ) (hm : 1 ≤ m),
        P.coeff degree * (m : ℝ) ^ degree ≤ (Y ^ zeta) ^
          (testAlpha degree (primeProportion (data.bases.base fixed.reference.2.1) p) / 1000) →
      ∀ (twist : ℝ[X]) (htwist : twist.natDegree ≤ data.twistDegree),
      ∀ (active : Finset (OriginalLabel (TypeILabel data degree hdegree) (Fin 1) cutoff))
        (representation : RowRepresentation (typeIRows data degree cutoff hdegree P positions m)
          (originalOrder cutoff) active),
        RepresentationControl representation cutoff Y ((Y ^ zeta) ^ (rowOmega cutoff ^ 4))
          (Y ^ (-40 * cutoff * tau)) →
      ∀ (K : ℕ) (center : Fin K → ℤ) (bad : Finset ℕ), (K : ℝ) ≤ Y + 1 →
        (∀ n : Fin K, n.val ∉ bad → Y / 2 ≤ (center n : ℝ) ∧ (center n : ℝ) ≤ 3 * Y) →
      let order : active → ℕ := fun a => originalOrder cutoff a.val
      let value := fun (n : Fin K) (a : active) =>
        (typeIRows data degree cutoff hdegree P positions m a.val).eval (center n : ℝ)
      (∀ n : Fin K, n.val ∉ bad → RowNonresonance (value n)
        ((Y ^ zeta) ^ (weightF cutoff B : ℝ)) (Y ^ (-tau))) →
      let D : ℕ := grid.commonModulus / R
      ∃ (hD : 1 ≤ D) (hMD : grid.commonModulus ∣ D ^ 2),
        let U := ⌊Y ^ (2 * tau)⌋₊
        let b := constraintDenominator cutoff representation.denominator
        let coordinates := constraintCoordinates order cutoff representation.denominator D grid.commonModulus
          representation.denominator_pos hD grid.commonModulus_pos
          (fun a => (originalOrder_bounds (by omega : 2 ≤ cutoff) a.val).2) hMD
        let radius := constraintRadius order cutoff (Y ^ zeta)
        let weight := fun (n : Fin K) (u : Fin U) =>
          coordinates.weight radius (value n) (fun _ => 0) ((1 : ℤ) + u.val)
        let datum := polynomialPairDatum (globalLocalShape data degree 1 hdegree (Or.inl rfl)) P hP
          (fun _ : Fin 1 => (m : ℝ)) (fun _ => by exact_mod_cast (show m ≠ 0 from Nat.ne_of_gt hm))
          (fun label : TypeILabel data degree hdegree => (positions label.2.1 label.2.2 : ℝ))
          center b D R (Nat.one_le_pow _ _ representation.denominator_pos) hD
          (by exact pow_pos hp.pos _) twist htwist
        ∃ hweight : ∀ n u, 0 ≤ weight n u,
          LocalHypotheses grid
            (originalPairData (originalIntervalMass Y bad)
              (originalIntervalMass_nonneg hYpositive.le bad) weight hweight datum) := by
  filter_upwards [eventually_typeI_original_local_hypotheses_uniform_of_scale_bound
    data degree cutoff B hdegree hs hcutoff hB hcount hleading fixed hretained hmassBound hcap
    hbadBound hindep hp hpdvd hepsilonSmall hepsilonRows hepsilonOmega hnu hheight homega hC
    htau hzeta hsmall] with Y hlocal
  intro hYpositive
  exact hlocal hYpositive P hP le_rfl

/-- Paper: b:glob-coefficient-uniformity, b:mb-scalechecks,
b:sp-avoid, b:sp-lowform, b:sp-marg, b:sp-mix, b:sp-inner. The actual original
Type-I pairs satisfy every local hypothesis uniformly for a polynomial
chosen after the scale. Its leading coefficient has the prescribed
fourth-power allowance and the multiplier has the original Type-I reserve.
The original representation, data, natural step and constraint weight
remain unchanged throughout. -/
theorem eventually_typeI_original_local_hypotheses_uniform
    (data : GlobalData) (degree cutoff B : ℕ)
    (hdegree : 1 ≤ degree) (hs : 2 ≤ degree) (hcutoff : degree ≤ cutoff)
    (hB : cutoff + 10 ≤ B)
    (hcount : ∑ a : OriginalLabel (TypeILabel data degree hdegree) (Fin 1) cutoff,
      originalOrder cutoff a ≤ B)
    {leadingLower : ℝ} (hleadingLower : 0 < leadingLower)
    (fixed : LocalFixed (globalLocalShape data degree 1 hdegree (Or.inl rfl)))
    (hretained : fixed.retained = {fixed.reference})
    (hmassBound : 2 ≤ fixed.massBound) (hcap : fixed.testPower ≤ (1 / 1000 : ℝ))
    (hbadBound : 576 * (Fintype.card (TypeILabel data degree hdegree) : ℝ) *
      retainedHeightCap (localEpsilon fixed) fixed.windowLength ≤ fixed.badBound)
    (hindep : ∀ a, a ≠ fixed.reference.2.1 →
      ¬ MultiplicativelyDependent (data.bases.base a) (data.bases.base fixed.reference.2.1))
    {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ data.bases.base fixed.reference.2.1)
    (hepsilonSmall : localEpsilon fixed ≤ 1 / 1000)
    (hepsilonRows : localEpsilon fixed ≤ rowOmega cutoff ^ 4)
    (hepsilonOmega : localEpsilon fixed ≤ testOmega degree
      (primeProportion (data.bases.base fixed.reference.2.1) p)
      (baseSeparation data.bases.base fixed.reference.2.1) ^ 4)
    (hnu : fixed.testPower ≤ testNu degree
      (primeProportion (data.bases.base fixed.reference.2.1) p)
      (baseSeparation data.bases.base fixed.reference.2.1))
    (hheight : ∀ a, fixed.heightScale a = bottomExponent fixed.reference.2.1 degree
      (testRho degree (primeProportion (data.bases.base fixed.reference.2.1) p))
      (testAlpha degree (primeProportion (data.bases.base fixed.reference.2.1) p)) (1 / 10 : ℝ) a)
    (homega : rowOmega cutoff ≤ testOmega degree
      (primeProportion (data.bases.base fixed.reference.2.1) p)
      (baseSeparation data.bases.base fixed.reference.2.1))
    (hC : modulusConstant data.bases.count degree ≤ (weightC cutoff : ℝ))
    {tau zeta : ℝ} (htau : 0 < tau) (hzeta : 0 < zeta)
    (hsmall : zeta ≤ tau / (1000 * B * weightF cutoff B)) :
    ∀ᶠ Y : ℝ in atTop, ∀ hYpositive : 0 < Y,
      ∀ (P : ℝ[X]) (hP : P.natDegree = degree), leadingLower ≤ P.leadingCoeff →
      P.leadingCoeff ≤ (Y ^ zeta) ^ (testOmega degree
        (primeProportion (data.bases.base fixed.reference.2.1) p)
        (baseSeparation data.bases.base fixed.reference.2.1) ^ 4 / 100) →
      ∀ grid : LocalGrid fixed (localEpsilon fixed) (Y ^ zeta),
      (∀ a, grid.lowerHeight a = ceilingHeight
        (localBaseRadix fixed (localEpsilon fixed) (Y ^ zeta) a) (Y ^ zeta) (fixed.heightScale a)) →
      grid.retainedHeight = selectedHeight (localRadix fixed (localEpsilon fixed) (Y ^ zeta))
        (Y ^ zeta) (testAlpha degree (primeProportion (data.bases.base fixed.reference.2.1) p))
        (1 / 10 : ℝ) →
      let omega := testOmega degree (primeProportion (data.bases.base fixed.reference.2.1) p)
        (baseSeparation data.bases.base fixed.reference.2.1)
      let R : ℕ := p ^ primeScaleHeight p (Y ^ zeta)
        (testRho degree (primeProportion (data.bases.base fixed.reference.2.1) p))
      let M := polynomialBottomModuli fixed (localEpsilon fixed) (Y ^ zeta)
      ∀ commonMultiplier : ℕ, 1 ≤ commonMultiplier →
        grid.commonModulus = commonMultiplier * bottomLCM M →
        Nat.ModEq R (commonMultiplier * (bottomLCM M / M fixed.reference.2.1)) 1 →
        (∀ a, a ≠ fixed.reference.2.1 → M a ∣ grid.commonModulus / R) →
        (grid.commonModulus : ℝ) ≤ (Y ^ zeta) ^ modulusConstant data.bases.count degree →
      ∀ positions : GlobalPosition data,
        (∀ a, Function.Injective (positions a)) →
        (∀ a j, (positions a j : ℝ) ≤ (Y ^ zeta) ^ (omega ^ 4)) →
      ∀ (m : ℕ) (hm : 1 ≤ m),
        (m : ℝ) ^ degree ≤ (Y ^ zeta) ^
          (testAlpha degree (primeProportion (data.bases.base fixed.reference.2.1) p) / 250000) →
      ∀ (twist : ℝ[X]) (htwist : twist.natDegree ≤ data.twistDegree),
      ∀ (active : Finset (OriginalLabel (TypeILabel data degree hdegree) (Fin 1) cutoff))
        (representation : RowRepresentation (typeIRows data degree cutoff hdegree P positions m)
          (originalOrder cutoff) active),
        RepresentationControl representation cutoff Y ((Y ^ zeta) ^ (rowOmega cutoff ^ 4))
          (Y ^ (-40 * cutoff * tau)) →
      ∀ (K : ℕ) (center : Fin K → ℤ) (bad : Finset ℕ), (K : ℝ) ≤ Y + 1 →
        (∀ n : Fin K, n.val ∉ bad → Y / 2 ≤ (center n : ℝ) ∧ (center n : ℝ) ≤ 3 * Y) →
      let order : active → ℕ := fun a => originalOrder cutoff a.val
      let value := fun (n : Fin K) (a : active) =>
        (typeIRows data degree cutoff hdegree P positions m a.val).eval (center n : ℝ)
      (∀ n : Fin K, n.val ∉ bad → RowNonresonance (value n)
        ((Y ^ zeta) ^ (weightF cutoff B : ℝ)) (Y ^ (-tau))) →
      let D : ℕ := grid.commonModulus / R
      ∃ (hD : 1 ≤ D) (hMD : grid.commonModulus ∣ D ^ 2),
        let U := ⌊Y ^ (2 * tau)⌋₊
        let b := constraintDenominator cutoff representation.denominator
        let coordinates := constraintCoordinates order cutoff representation.denominator D grid.commonModulus
          representation.denominator_pos hD grid.commonModulus_pos
          (fun a => (originalOrder_bounds (by omega : 2 ≤ cutoff) a.val).2) hMD
        let radius := constraintRadius order cutoff (Y ^ zeta)
        let weight := fun (n : Fin K) (u : Fin U) =>
          coordinates.weight radius (value n) (fun _ => 0) ((1 : ℤ) + u.val)
        let datum := polynomialPairDatum (globalLocalShape data degree 1 hdegree (Or.inl rfl)) P hP
          (fun _ : Fin 1 => (m : ℝ)) (fun _ => by exact_mod_cast (show m ≠ 0 from Nat.ne_of_gt hm))
          (fun label : TypeILabel data degree hdegree => (positions label.2.1 label.2.2 : ℝ))
          center b D R (Nat.one_le_pow _ _ representation.denominator_pos) hD
          (by exact pow_pos hp.pos _) twist htwist
        ∃ hweight : ∀ n u, 0 ≤ weight n u,
          LocalHypotheses grid
            (originalPairData (originalIntervalMass Y bad)
              (originalIntervalMass_nonneg hYpositive.le bad) weight hweight datum) := by
  have hlambda := primeProportion_pos (data.bases.base_ge_two fixed.reference.2.1) hp hpdvd
  have hlambda1 := (primeProportion_bounds (data.bases.base_ge_two fixed.reference.2.1) p).2
  have hsep := baseSeparation_pos data.bases.base data.bases.base_ge_two fixed.reference.2.1 hindep
  filter_upwards [(tendsto_rpow_atTop hzeta).eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_typeI_original_local_hypotheses_uniform_of_scale_bound
      data degree cutoff B hdegree hs hcutoff hB hcount hleadingLower fixed hretained hmassBound hcap
      hbadBound hindep hp hpdvd hepsilonSmall hepsilonRows hepsilonOmega hnu hheight homega hC
      htau hzeta hsmall] with Y hN hlocal
  intro hYpositive P hP hleadingBound hleadingHeight grid hlower htarget
  dsimp only
  intro commonMultiplier hcommonMultiplier hcommon hmod hforeign hMsize positions hinjective
    hpositions m hm hmheight
  have hcoeff : P.coeff degree = P.leadingCoeff := by rw [← hP]; rfl
  have hscale := typeI_leading_multiplier_scale_bound hs hlambda hlambda1 hsep hN
    (Nat.cast_nonneg m) hleadingHeight hmheight
  exact hlocal hYpositive P hP (by simpa only [hcoeff] using hleadingBound)
    grid hlower htarget commonMultiplier hcommonMultiplier hcommon hmod hforeign hMsize
    positions hinjective hpositions m hm (by simpa only [hcoeff] using hscale)

end
end GelfondSarnak.Transfer.PolynomialRows
