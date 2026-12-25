module

public import GelfondSarnak.Transfer.PolynomialRows.LowerForm.ExactDegree

@[expose] public section

/-! # The genuine auxiliary row construction feeds the original polynomial degree -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters

/-- Paper: b:sp-lowform. The actual selected-row weight uses the auxiliary cutoff, including its
literal denominator b^(cutoff+2), while the exact local remainder retains the original polynomial
degree. -/
theorem eventually_actual_lower_affine_form_exact_degree {Position Group : Type*}
    [Fintype Position] [Fintype Group] (degree cutoff B : ℕ)
    (hdegree : 1 ≤ degree) (hcutoff : degree ≤ cutoff) (haux : 2 ≤ cutoff) (hB : cutoff + 10 ≤ B)
    (hcard : Fintype.card (OriginalLabel Position Group cutoff) ≤ B)
    {tau zeta : ℝ} (htau : 0 < tau) (hzeta : 0 < zeta)
    (hsmall : zeta ≤ tau / (1000 * B * weightF cutoff B)) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ (polynomial : Position → ℝ[X]) (constant : Group → ℝ),
        (∀ i, (polynomial i).natDegree ≤ degree) →
      ∀ (active : Finset (OriginalLabel Position Group cutoff))
        (representation : RowRepresentation (originalRows cutoff polynomial constant) (originalOrder cutoff) active),
        RepresentationControl representation cutoff Y ((Y ^ zeta) ^ (rowOmega cutoff ^ 4))
          (Y ^ (-40 * cutoff * tau)) →
      ∀ (D M R u : ℕ) (hD : 1 ≤ D) (hM : 1 ≤ M), 1 ≤ R → 1 ≤ u →
      ∀ hMD : M ∣ D ^ 2,
        M = D * R → (D : ℝ) ≤ (Y ^ zeta) ^ ((weightC cutoff : ℝ) + 1) →
        (R : ℝ) ≤ Y ^ zeta → (u : ℝ) ≤ Y ^ (2 * tau) →
      ∀ n : ℤ, Y / 2 ≤ (n : ℝ) → (n : ℝ) ≤ 3 * Y →
      let order : active → ℕ := fun a => originalOrder cutoff a.val
      let data := constraintCoordinates order cutoff representation.denominator D M
        representation.denominator_pos hD hM (fun a => (originalOrder_bounds haux a.val).2) hMD
      let radius := constraintRadius order cutoff (Y ^ zeta)
      let d := constraintDenominator cutoff representation.denominator * D * u
      data.weight radius (fun a => (originalRows cutoff polynomial constant a.val).eval (n : ℝ)) (fun _ => 0) u ≠ 0 →
      ∀ Q : ℝ, 0 < Q → Q ≤ Y ^ zeta →
      ∀ (i : Position) (x z : ℤ), |(x : ℝ)| ≤ 2 * (Y ^ zeta) ^ 2 → |(z : ℝ)| ≤ 2 * (Y ^ zeta) ^ 2 →
        Int.ModEq (R : ℤ) z x →
      ∃ remainder : ℝ[X], remainder.natDegree ≤ degree ∧
        (∀ t : ℤ, ∃ multiple : ℤ,
          (polynomial i).eval ((n : ℝ) + z + (d : ℝ) * t) = (polynomial i).eval ((n : ℝ) + z) +
            (d : ℝ) * (polynomial i).derivative.eval ((n : ℝ) + x) * t +
              remainder.eval (t : ℝ) + (multiple : ℝ) * M) ∧
        (∀ t : ℝ, |t| ≤ 3 * Y ^ zeta → |remainder.eval t| ≤ (Q ^ 10)⁻¹) := by
  have hs : 1 ≤ cutoff := by omega
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_all_original_returns cutoff B hs hB hcard htau hzeta hsmall,
    (tendsto_rpow_atTop hzeta).eventually (eventually_quantitative_lower_form_exact_degree degree cutoff hdegree hcutoff)]
    with Y hY hall hlower
  intro polynomial constant hpolynomial active representation control D M R u hD hM hR hu hMD hMrelation
    hDHeight hRHeight huHeight n hnLow hnHigh
  dsimp only
  intro hsupport Q hQ hQN i x z hx hz hcongruent
  have hN : 1 ≤ Y ^ zeta := Real.one_le_rpow hY hzeta.le
  have returns := hall (originalRows cutoff polynomial constant) (originalOrder cutoff)
    (fun a => (originalOrder_bounds haux a).1) (fun a => (originalOrder_bounds haux a).2)
    active representation control D M u hD hM hu hMD hDHeight huHeight n hnLow hnHigh hsupport
  let b := constraintDenominator cutoff representation.denominator
  let d := b * D * u
  have hrelation : (b * u) * M = R * d := by rw [hMrelation]; exact constraint_linear_shift_relation _ _ _ _
  have hMdiv : M ∣ d ^ 2 := (dvd_mul_right M b).trans (constraint_shift_square_dvd b D M u hMD)
  have hlinear : ∀ j, 2 ≤ j → j ≤ cutoff → circleNorm ((b * u : ℕ) * (taylor (n : ℝ) (polynomial i)).coeff j) ≤
      (Y ^ zeta) ^ (-((weightH cutoff * j : ℕ) : ℝ) + 1) := by
    intro j hj hjs
    have hh := returns (originalDerivativeLabel cutoff i j hj hjs) 1 (by omega)
      (by rw [originalDerivativeLabel_order]; omega)
    simpa only [originalDerivativeLabel_order, originalDerivativeLabel_eval, constraintPrefactor, ite_true, b] using hh
  have hhigher : ∀ j, 2 ≤ j → j ≤ cutoff → ∀ k, 2 ≤ k → k ≤ j →
      circleNorm ((d : ℝ) ^ k * (taylor (n : ℝ) (polynomial i)).coeff j / M) ≤
        (Y ^ zeta) ^ (-((weightH cutoff * j : ℕ) : ℝ) + 1) := by
    intro j hj hjs k hk hkj
    have hh := returns (originalDerivativeLabel cutoff i j hj hjs) k (by omega)
      (by rw [originalDerivativeLabel_order]; exact hkj)
    rw [originalDerivativeLabel_order, originalDerivativeLabel_eval,
      constraintPrefactor_cast hM hMdiv (by omega), if_neg (by omega : k ≠ 1)] at hh
    convert hh using 1 <;> congr 1 <;> ring
  obtain ⟨remainder, hdegreeR, hcongruence, herror⟩ := hlower (taylor (n : ℝ) (polynomial i))
    (by simpa only [natDegree_taylor] using hpolynomial i) (b * u) d M R hM hR hrelation
    (lower_form_modulus_bound cutoff D R M hMrelation hN hDHeight hRHeight)
    Q hQ hQN x z hx hz hcongruent hlinear hhigher
  refine ⟨remainder, hdegreeR, ?_, herror⟩
  intro t
  obtain ⟨multiple, he⟩ := hcongruence t
  refine ⟨multiple, ?_⟩
  simpa only [taylor_eval, derivative_taylor_eval, add_assoc, add_comm, add_left_comm] using he


end
end GelfondSarnak.Transfer.PolynomialRows
