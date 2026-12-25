module

public import GelfondSarnak.Transfer.PolynomialPairAffine
public import GelfondSarnak.Transfer.PolynomialPairLowerTests
public import GelfondSarnak.Transfer.PolynomialPairWeights
public import GelfondSarnak.Transfer.OriginalIntervalHypotheses

@[expose] public section

/-! # The four local hypotheses for the actual original polynomial pairs

The original row representation supplies both the constraint weight and the
lower-phase values. All thresholds precede the surviving row set. The only
branch-specific inputs are the root tests and the explicit selected-leading
linear avoidance, supplied by the Type-I and Type-II files.
-/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Polynomial PolynomialRows Targets Parameters Local Filter Drawing

/-- Paper: b:sp-avoid, b:sp-lowform, b:sp-marg, b:sp-mix, b:sp-inner.
The actual positive-draw weight on the unchanged original interval satisfies
all four local hypotheses. The affine identity, both original mass bounds,
and the full lower-test event are proved here; the statement has no assumed
local estimate, drawing law, affine form, or slope-distribution bound. -/
theorem eventually_polynomial_pair_hypotheses {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree)
    (cutoff B : ℕ) (hcutoff : shape.degree ≤ cutoff) (hB : cutoff + 10 ≤ B)
    (hcount : ∑ a : OriginalLabel (LocalLabel shape) (Fin shape.groups) cutoff,
      originalOrder cutoff a ≤ B)
    (hretained : fixed.retained = {fixed.reference})
    (hmassBound : 2 ≤ fixed.massBound) (hcap : fixed.testPower ≤ (1 / 1000 : ℝ))
    {tau zeta : ℝ} (htau : 0 < tau) (hzeta : 0 < zeta)
    (hsmall : zeta ≤ tau / (1000 * B * weightF cutoff B)) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ (hYpositive : 0 < Y),
      ∀ (P : ℝ[X]) (hP : P.natDegree = shape.degree)
        (multiplier : Fin shape.groups → ℝ) (hmultiplier : ∀ i, multiplier i ≠ 0)
        (position : LocalLabel shape → ℝ)
        (twist : ℝ[X]) (htwist : twist.natDegree ≤ shape.twistDegree),
      let polynomial := fun label : LocalLabel shape =>
        scaledInputPolynomial P (multiplier label.1) (position label)
      let constant := fun group : Fin shape.groups =>
        P.leadingCoeff * multiplier group ^ (shape.degree - 1)
      ∀ (active : Finset (OriginalLabel (LocalLabel shape) (Fin shape.groups) cutoff))
        (representation : RowRepresentation (originalRows cutoff polynomial constant)
          (originalOrder cutoff) active),
      RepresentationControl representation cutoff Y ((Y ^ zeta) ^ (rowOmega cutoff ^ 4))
        (Y ^ (-40 * cutoff * tau)) →
      ∀ (D M R : ℕ) (hD : 1 ≤ D) (hM : 1 ≤ M) (hR : 1 ≤ R)
        (hMD : M ∣ D ^ 2), M = D * R →
      (D : ℝ) ≤ (Y ^ zeta) ^ ((weightC cutoff : ℝ) + 1) →
      (R : ℝ) ≤ (Y ^ zeta) ^ (19 / 25 : ℝ) →
      ∀ (grid : LocalGrid fixed (localEpsilon fixed) (Y ^ zeta)) (H : ℕ),
      grid.commonModulus = M →
      2 ≤ localRadix fixed (localEpsilon fixed) (Y ^ zeta) →
      (localRadix fixed (localEpsilon fixed) (Y ^ zeta) : ℝ) ≤
        (Y ^ zeta) ^ (rowOmega cutoff ^ 4) →
      (∀ a, grid.lowerHeight a ≤ H) →
      576 * (Fintype.card (LocalLabel shape) : ℝ) * H ≤ fixed.badBound →
      ∀ (L : ℕ) (center : Fin L → ℤ) (bad : Finset ℕ), (L : ℝ) ≤ Y + 1 →
      (∀ n : Fin L, n.val ∉ bad →
        Y / 2 ≤ (center n : ℝ) ∧ (center n : ℝ) ≤ 3 * Y) →
      let order : active → ℕ := fun a => originalOrder cutoff a.val
      let value := fun (n : Fin L) (a : active) =>
        (originalRows cutoff polynomial constant a.val).eval (center n : ℝ)
      (∀ n : Fin L, n.val ∉ bad → RowNonresonance (value n)
        ((Y ^ zeta) ^ (weightF cutoff B : ℝ)) (Y ^ (-tau))) →
      let U := ⌊Y ^ (2 * tau)⌋₊
      let b := constraintDenominator cutoff representation.denominator
      let coordinates := constraintCoordinates order cutoff representation.denominator D M
        representation.denominator_pos hD hM
        (fun a => (originalOrder_bounds (by omega : 2 ≤ cutoff) a.val).2) hMD
      let radius := constraintRadius order cutoff (Y ^ zeta)
      let weight := fun (n : Fin L) (u : Fin U) =>
        coordinates.weight radius (value n) (fun _ => 0) ((1 : ℤ) + u.val)
      let datum := polynomialPairDatum shape P hP multiplier hmultiplier position center b D R
        (Nat.one_le_pow _ _ (by have := representation.denominator_pos; omega)) hD hR twist htwist
      (∀ n u, n.val ∉ bad → 0 < weight n u → LocalRootTests grid (datum n u)) →
      (∀ n : Fin L, n.val ∉ bad →
        ∀ i : lowerTestFamily H (localRadix fixed (localEpsilon fixed) (Y ^ zeta))
          (fun label : LocalLabel shape => grid.lowerHeight label.2.1) (LocalNear grid),
        ∀ z : ℤ, z ≠ 0 → |(z : ℝ)| ≤ (Y ^ zeta) ^ (10 * rowOmega cutoff) →
          LinearRowAvoidance (value n)
            (fun a => linearConstraintMultiplier cutoff representation.denominator (order a))
            ((Y ^ zeta) ^ (40 * (weightG cutoff B : ℝ)))
            ((z : ℝ) * selectedSlopeBeta shape.degree (P.coeff shape.degree)
              (fun label : LocalLabel shape => multiplier label.1) position b D
              (fun label height => (localBaseRadix fixed (localEpsilon fixed)
                (Y ^ zeta) label.2.1 : ℝ) ^ height)
              fixed.reference grid.targetModulus i.val)
            (Y ^ (-(3 * tau / 2)))) →
      ∃ hweight : ∀ n u, 0 ≤ weight n u,
        LocalHypotheses grid
          (originalPairData (originalIntervalMass Y bad)
            (originalIntervalMass_nonneg hYpositive.le bad)
            weight hweight datum) := by
  have hr : 2 ≤ cutoff := by omega
  have hcard := (originalLabel_card_le_order_sum hr).trans hcount
  have hsum (active : Finset (OriginalLabel (LocalLabel shape) (Fin shape.groups) cutoff)) :
      ∑ a : active, originalOrder cutoff a.val ≤ B := by
    simpa only [constraintLabel_card] using originalConstraintLabel_card_le active hcount
  have hslopes (active : Finset (OriginalLabel (LocalLabel shape) (Fin shape.groups) cutoff)) :=
    eventually_polynomial_pair_slope_tests fixed hs (fun a : active => originalOrder cutoff a.val)
      cutoff B hcutoff hB (fun a => (originalOrder_bounds hr a.val).1)
      (fun a => (originalOrder_bounds hr a.val).2) (hsum active) htau hzeta hsmall
  have hmeans (active : Finset (OriginalLabel (LocalLabel shape) (Fin shape.groups) cutoff)) :=
    eventually_polynomial_constraintWeight_mean_bounds (fun a : active => originalOrder cutoff a.val)
      cutoff B (by omega) hB (fun a => (originalOrder_bounds hr a.val).1)
      (fun a => (originalOrder_bounds hr a.val).2) (hsum active) htau hzeta hsmall
  filter_upwards [eventually_ge_atTop (3 : ℝ),
    eventually_floor_rpow_bounds (show 0 < 2 * tau by positivity),
    eventually_all.mpr hslopes, eventually_all.mpr hmeans,
    eventually_polynomial_pair_affine_form fixed hs cutoff hcutoff hretained hcap B hB hcard
      htau hzeta hsmall] with Y hY hU hslopes hmeans haffine
  intro hYpositive P hP multiplier hmultiplier position twist htwist
  dsimp only
  intro active representation control D M R hD hM hR hMD hMR hDheight hRheight
    grid H hcommon hQ hQheight hheight hconstant L center bad hL hcenter
  intro hvalue hroot havoid
  let order : active → ℕ := fun a => originalOrder cutoff a.val
  let polynomial := fun label : LocalLabel shape =>
    scaledInputPolynomial P (multiplier label.1) (position label)
  let constant := fun group : Fin shape.groups =>
    P.leadingCoeff * multiplier group ^ (shape.degree - 1)
  let value := fun (n : Fin L) (a : active) =>
    (originalRows cutoff polynomial constant a.val).eval (center n : ℝ)
  let N := Y ^ zeta
  let U := ⌊Y ^ (2 * tau)⌋₊
  let b := constraintDenominator cutoff representation.denominator
  let coordinates := constraintCoordinates order cutoff representation.denominator D M
    representation.denominator_pos hD hM (fun a => (originalOrder_bounds hr a.val).2) hMD
  let radius := constraintRadius order cutoff N
  let weight := fun (n : Fin L) (u : Fin U) =>
    coordinates.weight radius (value n) (fun _ => 0) ((1 : ℤ) + u.val)
  have hYpos : 0 < Y := by linarith
  have hN : 1 ≤ N := Real.one_le_rpow (by linarith) hzeta.le
  have hweight : ∀ n u, 0 ≤ weight n u := by
    intro n u
    exact (polynomial_constraintWeight_bounds order cutoff B representation.denominator D M
      (by omega) hB (hsum active) representation.denominator_pos hD hM
      (fun a => (originalOrder_bounds hr a.val).2) hMD hN (value n) (fun _ => 0)
      ((1 : ℤ) + u.val)).1
  refine ⟨hweight, ?_⟩
  let datum := polynomialPairDatum shape P hP multiplier hmultiplier position (U := U) center b D R
    (Nat.one_le_pow _ _ representation.denominator_pos) hD hR twist htwist
  let slope := polynomialPairSlope shape P multiplier position (U := U) center b D N
  let outer := originalIntervalMass Y bad (L := L)
  have houter := originalIntervalMass_nonneg hYpos.le bad (L := L)
  have houterGood (n : Fin L) : 0 < outer n ↔ n.val ∉ bad :=
    originalIntervalMass_pos_iff hYpos bad n
  have hdenomHeight := control.height.1
  have hRheight' : (R : ℝ) ≤ N := hRheight.trans (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hN (by norm_num : (19 / 25 : ℝ) ≤ 1))
  apply originalIntervalPairData_hypotheses grid hretained hmassBound hY hL bad
    weight hweight datum slope hU.1
  · intro n hn
    exact (hmeans active representation.denominator D M representation.denominator_pos hD hM hMD
      hdenomHeight hDheight (value n) (hvalue n hn) (fun _ => 0) 1).2.1
  · intro n u hn hu
    exact ⟨hRheight, hroot n u hn hu⟩
  · exact haffine P hP multiplier hmultiplier position twist htwist active representation control
      D M R hD hM hR hMD hMR hDheight hRheight' L U hU.1 hU.2.2
      outer houter weight hweight center (fun n hn => hcenter n ((houterGood n).mp hn))
      (fun _ _ _ => rfl) grid hcommon
  · exact hslopes active representation.denominator D M R representation.denominator_pos
      hD hM hR hMD hdenomHeight hDheight grid H hQ hQheight hheight hconstant
      L outer houter ((originalIntervalMass_sum_le_four_thirds hY hL bad).trans (by norm_num))
      P hP multiplier hmultiplier position center twist htwist value
      (fun n hn => hvalue n ((houterGood n).mp hn)) weight hweight (fun _ _ _ => rfl)
      (fun n hn => havoid n ((houterGood n).mp hn))

end GelfondSarnak.Transfer
