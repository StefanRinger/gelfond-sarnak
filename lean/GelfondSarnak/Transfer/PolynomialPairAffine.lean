module

public import GelfondSarnak.Transfer.PolynomialPairData
public import GelfondSarnak.Transfer.PolynomialAuxiliaryAffineForm

@[expose] public section

/-! # The actual original pair weights supply the local affine hypothesis -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Polynomial PolynomialRows Targets Parameters Filter

/-- Paper: b:sp-avoid, b:sp-lowform, b:sp-trans. On the literal original center/draw
measure, the actual constraint weights give the exact local affine hypothesis. The positive
draw is 1+u, the step is b D (1+u), and all zero-mass atoms remain. -/
theorem eventually_polynomial_pair_affine_form {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) (cutoff : ℕ) (hcutoff : shape.degree ≤ cutoff)
    (hretained : fixed.retained = {fixed.reference}) (hcap : fixed.testPower ≤ (1 / 1000 : ℝ))
    (B : ℕ) (hB : cutoff + 10 ≤ B)
    (hcard : Fintype.card (OriginalLabel (LocalLabel shape) (Fin shape.groups) cutoff) ≤ B)
    {tau zeta : ℝ} (htau : 0 < tau) (hzeta : 0 < zeta)
    (hsmall : zeta ≤ tau / (1000 * B * weightF cutoff B)) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ (P : ℝ[X]) (hP : P.natDegree = shape.degree)
        (multiplier : Fin shape.groups → ℝ) (hmultiplier : ∀ i, multiplier i ≠ 0)
        (position : LocalLabel shape → ℝ)
        (twist : ℝ[X]) (htwist : twist.natDegree ≤ shape.twistDegree),
      let polynomial := fun label : LocalLabel shape => scaledInputPolynomial P (multiplier label.1) (position label)
      let constant := fun group : Fin shape.groups => P.leadingCoeff * multiplier group ^ (shape.degree - 1)
      ∀ (active : Finset (OriginalLabel (LocalLabel shape) (Fin shape.groups) cutoff))
        (representation : RowRepresentation (originalRows cutoff polynomial constant) (originalOrder cutoff) active),
        RepresentationControl representation cutoff Y ((Y ^ zeta) ^ (rowOmega cutoff ^ 4))
          (Y ^ (-40 * cutoff * tau)) →
      ∀ (D M R : ℕ) (hD : 1 ≤ D) (hM : 1 ≤ M) (hR : 1 ≤ R)
        (hMD : M ∣ D ^ 2), M = D * R →
        (D : ℝ) ≤ (Y ^ zeta) ^ ((weightC cutoff : ℝ) + 1) →
        (R : ℝ) ≤ Y ^ zeta →
      ∀ (K U : ℕ), 0 < U → (U : ℝ) ≤ Y ^ (2 * tau) →
      ∀ (outer : Fin K → ℝ) (houter : ∀ n, 0 ≤ outer n)
        (weight : Fin K → Fin U → ℝ) (hweight : ∀ n u, 0 ≤ weight n u)
        (center : Fin K → ℤ),
        (∀ n, 0 < outer n → Y / 2 ≤ (center n : ℝ) ∧ (center n : ℝ) ≤ 3 * Y) →
      let order : active → ℕ := fun a => originalOrder cutoff a.val
      let constraints := constraintCoordinates order cutoff representation.denominator D M
        representation.denominator_pos hD hM (fun a => (originalOrder_bounds (by omega : 2 ≤ cutoff) a.val).2) hMD
      let radius := constraintRadius order cutoff (Y ^ zeta)
      (∀ n u, 0 < outer n → weight n u = constraints.weight radius
        (fun a => (originalRows cutoff polynomial constant a.val).eval (center n : ℝ))
          (fun _ => 0) ((1 : ℤ) + u.val)) →
      ∀ (grid : LocalGrid fixed (localEpsilon fixed) (Y ^ zeta)), grid.commonModulus = M →
        LocalAffineForm grid
          (originalPairData outer houter weight hweight
            (polynomialPairDatum shape P hP multiplier hmultiplier position center
              (constraintDenominator cutoff representation.denominator) D R
              (Nat.one_le_pow _ _ (by have := representation.denominator_pos; omega)) hD hR twist htwist))
          (originalPairSlopes (Y ^ zeta)
            (polynomialPairSlope shape P multiplier position center
              (constraintDenominator cutoff representation.denominator) D (Y ^ zeta))) := by
  filter_upwards [eventually_polynomial_local_affine_form_auxiliary fixed hs cutoff hcutoff
    hretained hcap B hB hcard htau hzeta hsmall] with Y haffine
  intro P hP multiplier hmultiplier position twist htwist
  dsimp only
  intro active representation control D M R hD hM hR hMD hMrelation hDheight hRheight
    K U hU hUheight outer houter weight hweight center hcenter hweightEq grid hcommon
  let b := constraintDenominator cutoff representation.denominator
  have hb : 1 ≤ b := Nat.one_le_pow _ _ (by have := representation.denominator_pos; omega)
  let datum : Fin K → Fin U → LocalDatum shape := polynomialPairDatum shape P hP multiplier hmultiplier position center b D R hb hD hR twist htwist
  let data := originalPairData outer houter weight hweight datum
  have hpositive (i : Fin (Fintype.card (Fin K × Fin U))) (hi : 0 < data.mass i) :=
    originalPairData_positive outer houter weight hweight datum hU i hi
  have hform := haffine P hP multiplier hmultiplier position twist htwist active representation control
    D M R hD hM hR hMD hMrelation hDheight hRheight
    (Fintype.card (Fin K × Fin U)) data.mass data.mass_nonneg
    (fun i => center (originalPairEnumeration K U i).1)
    (fun i => (originalPairEnumeration K U i).2.val + 1)
    (fun i => b * D * ((originalPairEnumeration K U i).2.val + 1))
    (fun _ => Nat.succ_pos _) (fun _ => Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.succ_pos _))
    (fun _ => rfl)
    (fun i _ => (show (((originalPairEnumeration K U i).2.val + 1 : ℕ) : ℝ) ≤ U by exact_mod_cast (originalPairEnumeration K U i).2.isLt).trans hUheight)
    (fun i hi => hcenter _ (hpositive i hi).1) ?_ grid hcommon
  · exact hform
  · intro i hi
    have hp := hpositive i hi
    have hw := (hweightEq (originalPairEnumeration K U i).1 (originalPairEnumeration K U i).2 hp.1).symm
    convert (ne_of_gt hp.2) using 1
    · simpa only [Nat.cast_add, Nat.cast_one, Int.natCast_add, Int.natCast_one, add_comm] using hw

end GelfondSarnak.Transfer
