module

public import GelfondSarnak.Transfer.PolynomialDataMeasure
public import GelfondSarnak.Transfer.PolynomialLocalLengths
public import GelfondSarnak.Transfer.PolynomialRows.LowerForm.ActualExactDegree

@[expose] public section

/-! # Auxiliary row weights preserve the exact local affine hypothesis -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Polynomial PolynomialRows Targets Parameters Filter

/-- Paper: b:sp-lowform, b:sp-trans. The actual original
constraint weight with an auxiliary cutoff supplies the unchanged `LocalAffineForm` on the true
translated polynomial data. Its polynomial identity is exact modulo the
original common modulus; its remainder is bounded on the entire original
real interval of the local window theorem. The local interval and input boxes are
discharged. The denominator uses the auxiliary cutoff, while the actual remainder degree stays at
the degree of the input polynomial. -/
theorem eventually_polynomial_local_affine_form_auxiliary {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) (cutoff : ℕ) (hcutoff : shape.degree ≤ cutoff) (hretained : fixed.retained = {fixed.reference})
    (hcap : fixed.testPower ≤ (1 / 1000 : ℝ)) (B : ℕ)
    (hB : cutoff + 10 ≤ B)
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
      ∀ (count : ℕ) (mass : Fin count → ℝ) (hmass : ∀ i, 0 ≤ mass i)
        (center : Fin count → ℤ) (u step : Fin count → ℕ)
        (hu : ∀ i, 1 ≤ u i) (hstep : ∀ i, 1 ≤ step i),
        (∀ i, step i = constraintDenominator cutoff representation.denominator * D * u i) →
        (∀ i, 0 < mass i → (u i : ℝ) ≤ Y ^ (2 * tau)) →
        (∀ i, 0 < mass i → Y / 2 ≤ (center i : ℝ) ∧ (center i : ℝ) ≤ 3 * Y) →
      let order : active → ℕ := fun a => originalOrder cutoff a.val
      let constraints := constraintCoordinates order cutoff representation.denominator D M
        representation.denominator_pos hD hM (fun a => (originalOrder_bounds (by omega : 2 ≤ cutoff) a.val).2) hMD
      let radius := constraintRadius order cutoff (Y ^ zeta)
      (∀ i, 0 < mass i → constraints.weight radius
        (fun a => (originalRows cutoff polynomial constant a.val).eval (center i : ℝ))
          (fun _ => 0) (u i) ≠ 0) →
      ∀ (grid : LocalGrid fixed (localEpsilon fixed) (Y ^ zeta)), grid.commonModulus = M →
        LocalAffineForm grid
          (polynomialLocalData shape P hP multiplier hmultiplier position mass hmass center step hstep
            R hR twist htwist)
          (polynomialLocalSlopes shape P multiplier position center step (Y ^ zeta)) := by
  filter_upwards [eventually_actual_lower_affine_form_exact_degree
    (Position := LocalLabel shape) (Group := Fin shape.groups) shape.degree cutoff B (by omega) hcutoff (by omega) hB hcard htau hzeta hsmall,
    eventually_polynomial_transfer_lengths fixed hs hcap hzeta] with Y hactual hlength
  intro P hP multiplier hmultiplier position twist htwist
  dsimp only
  intro active representation control D M R hD hM hR hMD hMrelation hDHeight hRHeight
    count mass hmass center u step hu hstep hstepEq huHeight hcenter
  intro hsupport grid hcommon
  intro i hi x
  have hi' : 0 < mass i := hi
  refine ⟨singleton_retained_slopes hretained _ i x, ?_⟩
  intro z hz hcongruent label
  have hQpos : (0 : ℝ) < localRadix fixed (localEpsilon fixed) (Y ^ zeta) := by
    apply Nat.cast_pos.mpr
    unfold localRadix
    exact pow_pos (by have := shape.base_ge_two fixed.reference.2.1; omega) _
  have hx := localOuterSample_input_bound (Y ^ zeta) x
  have h := hactual
    (fun label : LocalLabel shape => scaledInputPolynomial P (multiplier label.1) (position label))
    (fun group : Fin shape.groups => P.leadingCoeff * multiplier group ^ (shape.degree - 1))
    (fun label => scaledInputPolynomial_natDegree P hP.le _ _)
    active representation control D M R (u i) hD hM hR (hu i) hMD hMrelation hDHeight hRHeight
    (huHeight i hi') (center i) (hcenter i hi').1 (hcenter i hi').2 (hsupport i hi')
    (localRadix fixed (localEpsilon fixed) (Y ^ zeta) : ℝ) hQpos hlength.1
    label (x.val : ℤ) z (by simpa only [Int.cast_natCast] using hx) hz hcongruent
  obtain ⟨remainder, hdegree, hidentity, herror⟩ := h
  refine ⟨remainder, hdegree, ?_, ?_⟩
  · intro t _
    obtain ⟨multiple, heq⟩ := hidentity t
    refine ⟨multiple, ?_⟩
    simpa only [polynomialLocalData, polynomialLocalDatum, polynomialLocalSlopes,
      taylor_eval, hstepEq i, hcommon, Int.cast_natCast, add_assoc, add_comm, add_left_comm] using heq
  · intro v hv
    exact herror v (hv.trans (by linarith [hlength.2]))

end GelfondSarnak.Transfer
