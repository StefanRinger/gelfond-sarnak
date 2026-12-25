module

public import GelfondSarnak.Transfer.PolynomialRows.Connection.Arithmetic
public import GelfondSarnak.Transfer.PolynomialPairHypotheses
public import GelfondSarnak.Transfer.PolynomialGridReturn
public import GelfondSarnak.Transfer.PolynomialFixedSelection
public import GelfondSarnak.Transfer.PolynomialRootTests

@[expose] public section

/-! # All local hypotheses for the unchanged original Type-II pairs

The original representation is used for the original constraint weight.
The common hypotheses are rewritten once across the equality between the
degree coefficient and the leading coefficient. The same representation
is retained throughout. The actual root and lower-phase tests are proved
from the original joint good event.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace GelfondSarnak.Transfer.PolynomialRows.Connection
noncomputable section
open Classical Polynomial Filter Parameters TestGeometry Targets Drawing

/-- Paper: b:sp-rows, b:mb-upper, b:mb-slopeleading, b:mb-slopedifference,
b:sp-avoid, b:sp-lowform, b:sp-marg, b:sp-mix, b:sp-inner. Outside the single
original Type-II pair event, the actual center-and-positive-draw data
satisfy every hypothesis of the local window theorem. -/
theorem eventually_typeII_original_pair_hypotheses (data : GlobalData)
    (degree cutoff B : ℕ) (hdegree : 1 ≤ degree) (hs : 2 ≤ degree)
    (hcutoff : degree ≤ cutoff) (hB : cutoff + 10 ≤ B)
    (hcount : ∑ a : OriginalLabel (TypeIILabel data degree hdegree) (Fin 2) cutoff,
      originalOrder cutoff a ≤ B)
    (fixed : LocalFixed (globalLocalShape data degree 2 hdegree (Or.inr rfl)))
    (hretained : fixed.retained = {fixed.reference})
    (hmassBound : 2 ≤ fixed.massBound) (hcap : fixed.testPower ≤ (1 / 1000 : ℝ))
    (hindep : ∀ a, a ≠ fixed.reference.2.1 →
      ¬ MultiplicativelyDependent (data.bases.base a) (data.bases.base fixed.reference.2.1))
    {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ data.bases.base fixed.reference.2.1)
    (hnu : fixed.testPower ≤ testNu degree
      (primeProportion (data.bases.base fixed.reference.2.1) p)
      (baseSeparation data.bases.base fixed.reference.2.1))
    (heps : localEpsilon fixed ≤ testOmega degree
      (primeProportion (data.bases.base fixed.reference.2.1) p)
      (baseSeparation data.bases.base fixed.reference.2.1) ^ 4)
    (hepsRow : localEpsilon fixed ≤ rowOmega cutoff ^ 4)
    (hheight : ∀ a, fixed.heightScale a = bottomExponent fixed.reference.2.1 degree
      (testRho degree (primeProportion (data.bases.base fixed.reference.2.1) p))
      (testAlpha degree (primeProportion (data.bases.base fixed.reference.2.1) p))
      (degreeConstant degree) a)
    (homega : rowOmega cutoff ≤ testOmega degree
      (primeProportion (data.bases.base fixed.reference.2.1) p)
      (baseSeparation data.bases.base fixed.reference.2.1))
    (hC : modulusConstant data.bases.count degree ≤ (weightC cutoff : ℝ))
    (hbadBound : 576 * (Fintype.card (TypeIILabel data degree hdegree) : ℝ) *
      retainedHeightCap (localEpsilon fixed) fixed.windowLength ≤ fixed.badBound)
    {tau zeta : ℝ} (htau : 0 < tau) (hzeta : 0 < zeta)
    (hsmall : zeta ≤ tau / (1000 * B * weightF cutoff B)) :
    ∀ᶠ Y : ℝ in atTop, ∀ hYpositive : 0 < Y,
      ∀ grid : LocalGrid fixed (localEpsilon fixed) (Y ^ zeta),
      (∀ a, grid.lowerHeight a = ceilingHeight
        (localBaseRadix fixed (localEpsilon fixed) (Y ^ zeta) a) (Y ^ zeta) (fixed.heightScale a)) →
      grid.retainedHeight = selectedHeight (localRadix fixed (localEpsilon fixed) (Y ^ zeta))
        (Y ^ zeta) (testAlpha degree (primeProportion (data.bases.base fixed.reference.2.1) p))
        (degreeConstant degree) →
      let omega := testOmega degree (primeProportion (data.bases.base fixed.reference.2.1) p)
        (baseSeparation data.bases.base fixed.reference.2.1)
      let rho := testRho degree (primeProportion (data.bases.base fixed.reference.2.1) p)
      let R := p ^ primeScaleHeight p (Y ^ zeta) rho
      let M := polynomialBottomModuli fixed (localEpsilon fixed) (Y ^ zeta)
      let D := grid.commonModulus / R
      ∀ inverse : ℕ, 1 ≤ inverse → grid.commonModulus = inverse * bottomLCM M →
      Nat.ModEq R (inverse * (bottomLCM M / M fixed.reference.2.1)) 1 →
      (∀ a, a ≠ fixed.reference.2.1 → M a ∣ D) →
      (grid.commonModulus : ℝ) ≤ (Y ^ zeta) ^ modulusConstant data.bases.count degree →
      ∀ positions : GlobalPosition data,
      (∀ a, Function.Injective (positions a)) →
      (∀ a j, (positions a j : ℝ) ≤ (Y ^ zeta) ^ (omega ^ 4)) →
      ∀ (P : ℝ[X]) (hP : P.natDegree = degree),
      ∀ (multiplierLength : ℕ) (hLength : 1 ≤ multiplierLength) (first second : ℕ)
        (hfirst : first ∈ Finset.Ico multiplierLength (2 * multiplierLength))
        (hsecond : second ∈ Finset.Ico multiplierLength (2 * multiplierLength)),
      ¬ typeIIPairBad data degree hdegree positions grid p (P.coeff degree) first second →
      ∀ (twist : ℝ[X]) (htwist : twist.natDegree ≤ data.twistDegree),
      let polynomial := fun label : TypeIILabel data degree hdegree =>
        scaledInputPolynomial P (twoGroupMultiplier first second label.1 : ℝ)
          (positions label.2.1 label.2.2 : ℝ)
      let constant := fun group : Fin 2 =>
        P.coeff degree * (twoGroupMultiplier first second group : ℝ) ^ (degree - 1)
      ∀ (active : Finset (OriginalLabel (TypeIILabel data degree hdegree) (Fin 2) cutoff))
        (representation : RowRepresentation (originalRows cutoff polynomial constant)
          (originalOrder cutoff) active),
      RepresentationControl representation cutoff Y ((Y ^ zeta) ^ (rowOmega cutoff ^ 4))
        (Y ^ (-40 * cutoff * tau)) →
      ∀ (L : ℕ) (center : Fin L → ℤ) (bad : Finset ℕ), (L : ℝ) ≤ Y + 1 →
      (∀ n : Fin L, n.val ∉ bad → Y / 2 ≤ (center n : ℝ) ∧ (center n : ℝ) ≤ 3 * Y) →
      let order : active → ℕ := fun a => originalOrder cutoff a.val
      let value := fun (n : Fin L) (a : active) =>
        (originalRows cutoff polynomial constant a.val).eval (center n : ℝ)
      (∀ n : Fin L, n.val ∉ bad → RowNonresonance (value n)
        ((Y ^ zeta) ^ (weightF cutoff B : ℝ)) (Y ^ (-tau))) →
      ∃ (hD : 1 ≤ D) (hMD : grid.commonModulus ∣ D ^ 2),
      let U := ⌊Y ^ (2 * tau)⌋₊
      let b := constraintDenominator cutoff representation.denominator
      let coordinates := constraintCoordinates order cutoff representation.denominator D grid.commonModulus
        representation.denominator_pos hD grid.commonModulus_pos
        (fun a => (originalOrder_bounds (by omega : 2 ≤ cutoff) a.val).2) hMD
      let radius := constraintRadius order cutoff (Y ^ zeta)
      let weight := fun (n : Fin L) (u : Fin U) =>
        coordinates.weight radius (value n) (fun _ => 0) ((1 : ℤ) + u.val)
      let datum := polynomialPairDatum (globalLocalShape data degree 2 hdegree (Or.inr rfl))
        P hP (fun group => (twoGroupMultiplier first second group : ℝ))
        (twoGroupMultiplier_real_ne_zero hLength hfirst hsecond)
        (fun label => (positions label.2.1 label.2.2 : ℝ)) center b D R
        (Nat.one_le_pow _ _ representation.denominator_pos) hD (pow_pos hp.pos _) twist htwist
      ∃ hweight : ∀ n u, 0 ≤ weight n u,
        LocalHypotheses grid (originalPairData (originalIntervalMass Y bad)
          (originalIntervalMass_nonneg hYpositive.le bad) weight hweight datum) := by
  have hr : 2 ≤ cutoff := hs.trans hcutoff
  have hcard := (originalLabel_card_le_order_sum hr).trans hcount
  have hepsilon := localEpsilon_pos fixed
  have hepsSmall := (localEpsilon_le_testPower fixed hs).trans hcap
  have hbeta : (1 / 10 : ℝ) ≤ degreeConstant degree :=
    (by norm_num : (1 / 10 : ℝ) ≤ 1).trans (degreeConstant_ge_one hs)
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (tendsto_rpow_atTop hzeta).eventually (eventually_gt_atTop (1 : ℝ)),
    (tendsto_rpow_atTop hzeta).eventually
      (eventual_family_radix_bounds data.bases.base data.bases.base_ge_two fixed.reference.2.1 hepsilon),
    (tendsto_rpow_atTop hzeta).eventually
      (eventually_polynomial_lowerHeight_cap fixed hepsilon),
    (tendsto_rpow_atTop hzeta).eventually
      (eventually_polynomialGrid_return_factorization fixed hs hindep hp hpdvd hepsilon heps hbeta hheight),
    (tendsto_rpow_atTop hzeta).eventually
      (eventually_polynomial_typeII_roots fixed hs p hepsilon hnu),
    eventually_typeII_phase_avoidance data degree cutoff B hdegree hs hcutoff hB hcard fixed hretained
      hindep hp hpdvd hepsilon hbeta hepsSmall heps hheight homega hC htau hzeta hsmall,
    eventually_polynomial_pair_hypotheses fixed hs cutoff B hcutoff hB hcount hretained hmassBound hcap
      htau hzeta hsmall] with Y hY hN hradix hheightCap hfactor hroots havoid hpair
  intro hYpositive grid hlower htarget
  dsimp only
  intro inverse hinverse hcommon hmod hforeign hMsize positions hinjective hpositions P hP
    multiplierLength hLength first second hfirst hsecond hgood twist htwist
    active representation control L center bad hL hcenter hvalue
  subst degree
  let degree := P.natDegree
  have hP : P.natDegree = degree := rfl
  let omega := testOmega degree (primeProportion (data.bases.base fixed.reference.2.1) p)
    (baseSeparation data.bases.base fixed.reference.2.1)
  let rho := testRho degree (primeProportion (data.bases.base fixed.reference.2.1) p)
  let R := p ^ primeScaleHeight p (Y ^ zeta) rho
  let D := grid.commonModulus / R
  let H := retainedHeightCap (localEpsilon fixed) fixed.windowLength
  obtain ⟨hR2bottom, hR2common, hR, hD, hMR, hRdivD, hMD, hDle⟩ := hfactor grid hlower
  refine ⟨hD, hMD, ?_⟩
  have hQsize : (localRadix fixed (localEpsilon fixed) (Y ^ zeta) : ℝ) ≤
      (Y ^ zeta) ^ localEpsilon fixed := by
    rw [localRadix_eq_selected fixed (localEpsilon fixed) (Y ^ zeta)]
    have hh := (hradix fixed.reference.2.1).2.1
    simpa only [globalLocalShape, repeatedRadix_selected (data.bases.base_ge_two _)] using hh
  have hQ : 2 ≤ localRadix fixed (localEpsilon fixed) (Y ^ zeta) := by
    rw [localRadix_eq_selected fixed (localEpsilon fixed) (Y ^ zeta)]
    have hh := (hradix fixed.reference.2.1).2.2.1
    rw [repeatedRadix_selected (data.bases.base_ge_two _)] at hh
    exact (by norm_num : (2 : ℕ) ≤ 4).trans hh
  have hQheight : (localRadix fixed (localEpsilon fixed) (Y ^ zeta) : ℝ) ≤
      (Y ^ zeta) ^ (rowOmega cutoff ^ 4) :=
    hQsize.trans (Real.rpow_le_rpow_of_exponent_le hN.le hepsRow)
  have hDheight : (D : ℝ) ≤ (Y ^ zeta) ^ ((weightC cutoff : ℝ) + 1) := by
    apply (show (D : ℝ) ≤ grid.commonModulus by exact_mod_cast hDle).trans
    exact hMsize.trans (Real.rpow_le_rpow_of_exponent_le hN.le (by linarith))
  have hRheight : (R : ℝ) ≤ (Y ^ zeta) ^ (19 / 25 : ℝ) :=
    polynomial_returnModulus_bound fixed hs hp hpdvd hN.le
  have hgood' := hgood
  unfold typeIIPairBad at hgood'
  obtain ⟨hdiag, hrest⟩ := not_or.mp hgood'
  obtain ⟨hscalar, hupper⟩ := not_or.mp hrest
  have hcoeff : P.coeff degree = P.leadingCoeff := rfl
  have hreference : fixed.reference.1 = (1 : Fin 2) := by
    have hh := fixed.reference_last_group
    apply Fin.ext
    change fixed.reference.1.val + 1 = 2 at hh
    change fixed.reference.1.val = 1
    omega
  have hmultiplierReference (group : Fin 2) :
      (twoGroupMultiplier first second group : ℝ) =
        if group = fixed.reference.1 then (second : ℝ) else (first : ℝ) := by
    fin_cases group <;> simp [twoGroupMultiplier, hreference]
  have hlowerRoot (a : Fin (globalLocalShape data degree 2 hdegree (Or.inr rfl)).baseCount) :
      grid.lowerHeight a =
        ceilingHeight (localBaseRadix fixed (localEpsilon fixed) (Y ^ zeta) a) (Y ^ zeta)
          (bottomExponent fixed.reference.2.1 degree rho
            (testAlpha degree (primeProportion (data.bases.base fixed.reference.2.1) p))
            (degreeConstant degree) a) := by
    simpa only [globalLocalShape, hheight] using hlower a
  have htargetRoot : grid.targetModulus = selectedTargetModulus
      (data.bases.base fixed.reference.2.1)
      (actualRadixExponents data.bases.base fixed.reference.2.1 (Y ^ zeta)
        (localEpsilon fixed) fixed.reference.2.1)
      (Y ^ zeta) (testAlpha degree (primeProportion (data.bases.base fixed.reference.2.1) p))
      (degreeConstant degree) := by
    rw [LocalGrid.targetModulus, htarget,
      ← polynomialGrid_selected_radix fixed (localEpsilon fixed) (Y ^ zeta), polynomialGrid_radix]
    rfl
  have hpair' := hpair hYpositive P hP (fun group => (twoGroupMultiplier first second group : ℝ))
    (twoGroupMultiplier_real_ne_zero hLength hfirst hsecond)
    (fun label : TypeIILabel data degree hdegree => (positions label.2.1 label.2.2 : ℝ))
    twist htwist
  apply hpair' active representation control D grid.commonModulus R hD grid.commonModulus_pos hR
    hMD hMR hDheight hRheight grid H rfl hQ hQheight (hheightCap grid hlower) hbadBound
    L center bad hL hcenter hvalue
  · intro n u hn hu
    apply hroots grid hlowerRoot htargetRoot _ (P.coeff degree) (first : ℝ) (second : ℝ)
      ?_ rfl hupper
    intro group
    change P.leadingCoeff * (twoGroupMultiplier first second group : ℝ) ^ degree =
      P.coeff degree * (if group = fixed.reference.1 then (second : ℝ) else (first : ℝ)) ^ degree
    rw [hcoeff, hmultiplierReference group]
  · intro n hn i z hz0 hz
    have hnonres : RowNonresonance
        (fun a : active => (typeIIRows data degree cutoff hdegree P positions first second a).eval
          (center n : ℝ)) ((Y ^ zeta) ^ (weightF cutoff B : ℝ)) (Y ^ (-tau)) := by
      exact hvalue n hn
    have result := havoid grid hlower htarget inverse hinverse hcommon hmod hforeign hMsize
      H positions hinjective hpositions P hP.le first second hdiag hscalar active representation
      control (center n) (hcenter n hn).1 (hcenter n hn).2 hnonres i z hz0 hz
    convert result using 1 <;> rfl

end
end GelfondSarnak.Transfer.PolynomialRows.Connection
